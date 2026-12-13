"""Clean replay of the A280074 proof with Lean 4.33.1 and Mathlib v4.33.1."""
import argparse
import concurrent.futures
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import sys

ROOT = Path(__file__).resolve().parent
UPSTREAM = "806aceeff0cc60f4511264c11676106368250f18edbe8ff2d58eba6de30dadf6"
GENERATED = "1dd5ff3101db8c4893c15fbb633ba1c445779a264f1cabf34687369bb36bece0"
PAIR_DIGEST = "0b950cfaac64757dc28e54e2ae43f7b59e8f2a7b4752187d676479ef3ac20ae0"
MID_DIGEST = "7f50ad8a9e8f99b8ff69729ff25697973ac771ec29c9903870d6a31d45a66f1b"
VECTOR_DIGEST = "86a8f46a90758cb8ace95b21a3e8b66dd6371f004743693928efaf2ecdcb5c30"
HUGE_COUNTS = [21494, 21167, 20997, 20719, 20625, 20381, 20350, 20115,
               20066, 19928, 19841, 19768, 19746, 19629, 19489, 19475,
               19430, 19309, 19397, 19249, 19130, 19200, 19057, 19034,
               19125, 18899, 18959, 18884, 18767, 18806, 18860, 18785]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PRELUDE = [
    ("OMAReductions/R_oeis_a280074_R1", "reductions/oeis-a280074.R1.lean"),
    ("RunWitness", "proofs/oeis-a280074.R1.H1.lean"),
    ("Sieve", "Sieve.lean"),
    ("Consequence", "Consequence.lean"),
]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def expect_sources(files, expected):
    record = "".join(f"{digest(f)}  {f.name}\n" for f in files)
    if hashlib.sha256(record.encode()).hexdigest() != expected:
        raise SystemExit("Unexpected generated Lean sources")


def lane_size(kind, index):
    if kind == "probe":
        return 1
    if kind == "huge":
        return HUGE_COUNTS[index]
    total = {"low": 92933, "large": 92508}[kind]
    return (total + 31 - index) // 32


def check_execution(out, kind, i, n):
    lines = out.splitlines()
    last = f"complete {kind} {i}/{n} count={lane_size(kind, i)}"
    if not lines or lines[-1] != last or any("failure" in x for x in lines):
        raise SystemExit(f"Failed or incomplete {kind} lane {i}/{n}")


def audit(s, name, count):
    expected = re.findall(r"^#print axioms (\S+)$", (ROOT / (name + ".lean")).read_text(), re.M)
    if len(set(expected)) != count:
        raise SystemExit("Unexpected audit list")
    for th in expected:
        name = re.escape("'" + th + "'")
        if re.search(name + r" does not depend on any axioms", s):
            continue
        m = re.search(name + r" depends on axioms:\s*\[([^\]]*)\]", s)
        if not m or not {a.strip() for a in m[1].split(",")} <= ALLOWED:
            raise SystemExit("Unexpected or missing axiom report for " + th)


def replay(args, work):
    source = args.statement.resolve()
    if digest(source) != UPSTREAM:
        raise SystemExit("Different statement. Review the revision before replaying.")
    if "version 4.33.1," not in subprocess.check_output(["lean", "--version"], text=True):
        raise SystemExit("Expected Lean 4.33.1")
    env = os.environ.copy()
    paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    if not paths:
        raise SystemExit("Run with lake env in a Mathlib v4.33.1 project")
    env["LEAN_PATH"] = os.pathsep.join([str(work)] + paths)
    sysroot = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    env["LEAN_SYSROOT"] = str(sysroot)
    lean = str(sysroot / "bin" / "lean")
    leanc = str(sysroot / "bin" / "leanc")

    def run(cmd):
        result = subprocess.run(cmd, env=env, cwd=work, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        if result.stdout:
            print(result.stdout, end="", flush=True)
        result.check_returncode()
        return result.stdout

    def build(name, src=None, strict=True, native=False):
        file = name + ".lean"
        if src is not None or not (work / file).is_file():
            (work / file).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src if src is not None else ROOT / file, work / file)
        flags = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"] if strict else []
        if name.startswith("HugeBlock"):
            flags.append("-M3900")
        if name.startswith("Piece"):
            flags.append("-M6000")
        if native:
            flags.extend(["-c", name + ".c"])
        return run([lean, "-s262144", "-j1", *flags, "-o", name + ".olean", file])

    def group(tag, names, limit=7):
        with concurrent.futures.ThreadPoolExecutor(max_workers=min(limit, args.jobs)) as pool:
            list(pool.map(build, names))
        print("Checked", len(names), tag, "modules", flush=True)

    build("OMAStatements/S_oeis_a280074", source, strict=False)
    for name, rel in PRELUDE:
        build(name, ROOT.parent / rel)
    build("FiveSearch")
    group("fifth-power", [f"Grid{i:02d}" for i in range(45)])
    for name in ["FiveBatch", "FiveLogic", "FivePair", "FiveExclude", "FiveTransfer",
                 "FiveBoundary", "ForcedOne", "Signature"]:
        build(name)
    build("CubeCheck", native=True)
    build("CubeGenerator", native=True)
    run([leanc, "-O3", "-o", "make-cubes", "CubeCheck.c", "CubeGenerator.c"])
    run(["./make-cubes", "8"])
    parts = [f"CubePart{i}" for i in range(96)]
    record = "".join(f"{digest(work / (n + '.lean'))}  {n}.lean\n"
                     for n in sorted(parts) + ["CubeBatch"])
    if hashlib.sha256(record.encode()).hexdigest() != GENERATED:
        raise SystemExit("Unexpected certificate source digest")
    group("cube", list(reversed(parts)))
    for name in ["CubeProof", "CubeGap", "CubeBatch", "CubeTransfer"]:
        build(name)
    build("FourSearch", native=args.run_four or args.run_three or args.bands)
    for name in ["FourLogic", "FourPair", "FourBlock"]:
        build(name)
    group("fourth-power prime table", [f"Block{i}" for i in range(5)])
    for name in ["FourCovers", "FourExclude", "FourBoundary", "Integrated"]:
        build(name)
    audit(build("AuditKernel"), "AuditKernel", 22)
    build("LargeFour")
    build("TopLemma")
    group("large fourth-power base", [f"Top{i:02d}" for i in range(47)])
    for name in ["TopCover", "Refinement"]:
        build(name)
    audit(build("AuditLarge"), "AuditLarge", 7)
    build("DenseFour")
    group("seven assigned positions", [f"Dense{i}" for i in range(8)])
    for name in ["DenseBatch", "DenseLogic", "DenseResult"]:
        build(name)
    audit(build("AuditDense"), "AuditDense", 7)
    print("PASS 36 axiom reports through DenseResult.", flush=True)
    if args.full:
        build("RectFour")
        build("BridgeFour")
        dest = work / "generated"
        dest.mkdir()
        run([sys.executable, str(ROOT / "pair_blocks.py"), str(dest)])
        files = sorted(dest.glob("*.lean"))
        if len(files) != 2558:
            raise SystemExit("Unexpected fourth-power module count")
        expect_sources(files, PAIR_DIGEST)
        for f in files:
            f.rename(work / f.name)
        build("PairBasis")
        build("PairGlue")
        tasks = [row.split() for row in (dest / "order-pairs").read_text().splitlines()]
        if {n for _, n in tasks} != {f"Piece{i:05d}" for i in range(2521)}:
            raise SystemExit("Unexpected fourth-power plan")
        group("heavy", [n for w, n in tasks if int(w) > 80000], 3)
        group("pair", [n for w, n in tasks if int(w) <= 80000])
        for i in range(35):
            build(f"Join{i:03d}")
        build("CombinedPairs")
        build("KernelFour")
        audit(build("AuditPairs"), "AuditPairs", 6)
        print("PASS 42 axiom reports including the complete fourth-power case.", flush=True)
        build("MidCheck", native=True)
        build("MidGenerator", native=True)
        run([leanc, "-O3", "-o", "gen-mid", "MidCheck.c", "MidGenerator.c"])
        run(["./gen-mid", "8"])
        parts = [f"MidPart{i}" for i in range(302)]
        expect_sources([work / (n + ".lean") for n in sorted(parts) + ["MidBatch"]], MID_DIGEST)
        build("MidProof")
        build("MidGap")
        group("second cube certificate", list(reversed(parts)), 3)
        build("MidBatch")
        build("Census", ROOT.parent / "Census.lean")
        for name in ["ThreeSearch", "ThreeLow", "CubicRun"]:
            build(name, native=args.run_three or (args.bands and name == "ThreeSearch"))
        for name in ["ThreeProducts", "ThreeReject", "ThreeMasks", "ThreeConnect",
                     "ThreePair", "ThreeWalk", "ThreeTable", "ThreeStructure",
                     "ThreeBottom", "ThreeCases", "ThreeConclusion", "CubicLanes", "CubicResult"]:
            build(name)
        audit(build("AuditCubic"), "AuditCubic", 18)
        print("PASS 60 axiom reports. Cubic.byGroups still takes three Boolean equalities.",
              flush=True)
    if args.vectors:
        run([sys.executable, str(ROOT / "vector_blocks.py"), str(work)])
        packs = [f"HugeBlock{i:03d}" for i in range(307)]
        expect_sources([work / (n + ".lean") for n in packs + ["VectorCore", "HugeFinish"]],
                       VECTOR_DIGEST)
        for name in ["VectorCheck", "VectorCore", "VectorDigits", "VectorArithmetic",
                     "VectorStreak", "VectorProof"]:
            build(name)
        group("packed cube", packs, 6)
        build("HugeFinish")
        build("PackedResult")
        audit(build("AuditVectors"), "AuditVectors", 14)
        print("PASS 74 axiom reports including Cubic.hugeVerified. "
              "Cubic.fromLanes still takes two Boolean equalities.", flush=True)
    if args.bands:
        from high_blocks import strips
        from dual_blocks import plan as dual_plan
        from near_blocks import plan as near_plan

        def slices(script, jobs, tag, limit=3):
            def check_unit(job):
                return run([sys.executable, str(ROOT / script), str(work), str(job)])
            with concurrent.futures.ThreadPoolExecutor(max_workers=min(limit,args.jobs)) as pool:
                list(pool.map(check_unit, jobs))
            print("Checked", len(jobs), tag, "modules.", flush=True)

        def generator(name, target, extra=()):
            build(name, native=True)
            run([leanc, "-O3", "-o", target, name + ".c", *extra, "ThreeSearch.c",
                 "FourSearch.c", "MidCheck.c"])

        build("HighCheck",native=True)
        generator("HighGen","hgen",["HighCheck.c"])
        generator("NearGen","ngen")
        for name in ("HighSummary","HighLoader","HighDigits","HighMargins","HighResult",
                     "ShortColumns","HighCover","HighGap","HighConnect","NearSearch",
                     "NearVotes","NearSteps","NearProof","NearRows","NearLoader",
                     "NearCover","NearGlue","MediumLink"):
            build(name)

        axes = list(strips())
        cells = [f"Cell{n}" for i,x,y,g in axes for n,a,b in g]
        panels = near_plan()
        if (len(axes),len(cells),len(panels)) != (28,287,146):
            raise SystemExit("Unexpected pair partition")
        slices("high_blocks.py",[f"Line{i}" for i,*_ in axes],"prime lists")
        slices("high_blocks.py",list(reversed(cells)),"inverse checks")
        slices("high_blocks.py",[f"Band{i}" for i,*_ in axes],"band",1)
        slices("near_blocks.py",list(range(len(panels))),"small products")
        run([sys.executable, str(ROOT / "group_bands.py"), str(work)])
        expect_sources([work / "SmallPanels.lean",work / "AllBands.lean"],
                       "b44e6ad0679446168491ee072a0a556cfb6e20d6fc2076b2efcc3d717061bee6")
        for name in ("SmallPanels","AllBands","MediumConclusion"):
            build(name)
        audit(build("AuditMedium"),"AuditMedium",12)
        print("PASS 86 axiom reports through all pairs of medium bases.",flush=True)

    if args.dual:
        generator("DualGen","dgen")
        for name in ("SecondPair","SecondCover","SecondLink","DualGrid","DualArithmetic",
                     "DualVotes","DualSteps","DualComplete","DualRows","DualCut",
                     "SkipD","SkipPack","SkipRanges","SkipFast","FastRoot",
                     "FastGcd","SkipNext1","SkipNext2","SkipNext3","SkipMore",
                     "DualRapid"):
            build(name)
        bands, sections = dual_plan()
        if (len(bands),len(sections)) != (44,106):
            raise SystemExit("Unexpected second-base partition")
        slices("dual_blocks.py",[f"Stem{i}" for i in range(len(bands))],"second-base lists")
        slices("dual_blocks.py",list(range(len(sections))),"second-base checks")
        run([sys.executable,str(ROOT / "dual_blocks.py"),str(work),"Finish"])
        build("DualFinish")
        audit(build("AuditDual"),"AuditDual",6)
        print("PASS 92 axiom reports through the second-base proof.",flush=True)

    if args.kernel:
        for name in ("FanCheck","FanGrid","FanMod","FanLight","FanMarks","FanWindow",
                     "FanBlock","FanWeights","FanPlate","FanLayout","FanLiteral",
                     "FanTrack","FanWork","FanRange","FanForge","FanConclusion"):
            build(name)

        run([sys.executable, str(ROOT / "fan_shapes.py"), str(work)])
        tables = [f"FanTable{i}" for i in range(3,8)]
        expect_sources([work / (n + ".lean") for n in tables],
                       "d2a8b30ca924b5f5c3bb9021855a0ce13bb8e053fc7c7b93f1e5e8230d946f7d")
        group("position table",tables,2)
        for name in ("FanTables","FanCount","FanFast","FanFirst","FanLeaves","FanRealize",
                     "FanSeries","FanExtended","FanMore"):
            build(name)
        for f in ("fan_blocks.py","fan_inner.py","fan_unite.py"):
            run([sys.executable,str(ROOT / f),str(work)])
        def tasks(key, count):
            names = [s.split()[0] for s in (work / (key + ".tasks")).read_text().splitlines()]
            if len(names) != count or len(set(names)) != count:
                raise SystemExit("Unexpected module list for " + key)
            return names
        outer = tasks("outer",1994)
        parts = tasks("inner_parts",532)
        leaves = tasks("inner_leaves",49)
        fragments = tasks("inner_fragments",48)
        rows = tasks("inner_rows",950)
        sectors = tasks("inner_sectors",424)
        expect_sources([work / (n + ".lean") for n in sorted(outer)],
                       "ff2c126760b5eb72a340cf9f1dfc172c0d3c840fe1230cbb35cfbf477946dba5")
        names = parts + leaves + fragments + rows + sectors + ["FanUnion"]
        expect_sources([work / (n + ".lean") for n in sorted(names)],
                       "5fc819524c0f30217038b2de2562677e21f822d9e4a8ca0b0a45828b29522edf")
        group("outer intervals",outer,5)
        group("position batches",parts,4)
        group("large tuple joins",leaves,3)
        group("inner subintervals",fragments,3)
        group("inner intervals",rows,4)
        group("second bases",sectors,3)
        build("FanUnion")
        audit(build("AuditFan"),"AuditFan",18)
        print("PASS 110 axiom reports through Fan.finish.",flush=True)
        build("FinalLink")
        audit(build("AuditFinal"),"AuditFinal",4)
        print("PASS 114 axiom reports. A280074.main has the original type.", flush=True)
        build("OMAReductions/R_oeis_a280074_R3", ROOT / "StepRoot.lean")
        build("StepBridge")
        build("StepClosure")
        audit(build("AuditSteps"), "AuditSteps", 7)
        print("PASS 121 axiom reports. All four R3 hypotheses are discharged.", flush=True)

    if args.run_three:
        run([leanc, "-O3", "-o", "run-cubic", "FourSearch.c", "MidCheck.c",
             "ThreeSearch.c", "ThreeLow.c", "CubicRun.c"])

        def cubic_lane(job):
            kind, i, n = job
            out = run(["./run-cubic", kind, str(i), str(n)])
            check_execution(out, kind, i, n)

        jobs = [("probe", i, 4) for i in range(4)]
        jobs += [(kind, i, 32) for kind in ("low", "large", "huge") for i in range(32)]
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            list(pool.map(cubic_lane, jobs))
        print("PASS compiled Lean cube search. No Boolean equality is added to the kernel.")
    if args.run_four:
        build("RunFour", native=True)
        run([leanc, "-O3", "-o", "four", "FourSearch.c", "RunFour.c"])
        def lane(j):
            return run(["./four", str(j), str(args.jobs)])
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            out = "".join(pool.map(lane, range(args.jobs)))
        for tag, count in [("low", 4197), ("high", 17843)]:
            matches = re.findall(r"Lane (\d+) " + tag + r" (\d+) OK", out)
            if (sorted(int(i) for i, _ in matches) != list(range(args.jobs))
                    or sum(int(k) for _, k in matches) != count):
                raise SystemExit("Incomplete fourth-power run for " + tag)
        print("PASS compiled Lean fourth-power search. This step supplies no kernel theorem.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("statement", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--run-four", action="store_true", help="also execute the compiled search")
    parser.add_argument("--full", action="store_true",
                        help="include the fourth-power kernel proofs and cubic correctness proofs")
    parser.add_argument("--vectors", action="store_true",
                        help="also check all huge cube bases in the kernel, implies --full")
    parser.add_argument("--run-three", action="store_true",
                        help="also run the compiled cubic computation, implies --full")
    parser.add_argument("--bands", action="store_true",help="include the medium pairs and --vectors")
    parser.add_argument("--dual", action="store_true",help="include the second-base proof and --bands")
    parser.add_argument("--kernel", action="store_true",help="check all cases and the original theorem")
    opts = parser.parse_args()
    opts.dual = opts.dual or opts.kernel
    opts.bands = opts.bands or opts.dual
    opts.vectors = opts.vectors or opts.bands
    opts.full = opts.full or opts.run_three or opts.vectors
    if opts.jobs < 1:
        parser.error("--jobs must be positive")
    with tempfile.TemporaryDirectory() as folder:
        replay(opts, Path(folder).resolve())
