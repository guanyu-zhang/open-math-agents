"""Generate integer packs and individual kernel proofs for Cubic.allHuge."""
from pathlib import Path
from math import isqrt
import argparse
import ast

THRESHOLD = 1200001
STOP = 10920853
LIMIT = 15629706728408103441375
LANES = 2048


def primes():
    a = bytearray(b'\1') * STOP
    for i in range(2, isqrt(STOP - 1)+1):
        if a[i]:
            a[i*i::i] = bytes((STOP-1-i*i)//i + 1)
    return a


def fold(f, xs):
    if len(xs) == 1:
        return xs[0]
    n = len(xs)//2
    return f(fold(f, xs[:n]), fold(f, xs[n:]))


def core(small):
    return """import VectorCheck

namespace BatchCube

def odds : List Nat := """ + str(small) + """

def Valid (a n : Nat) : Prop :=
  ∃ k z, sliceOK a n k z = true ∧ (rightMs a).all (check k odds z) = true

theorem both {f : Nat → Bool} {xs ys : List Nat}
    (a : xs.all f = true) (b : ys.all f = true) :
    (xs ++ ys).all f = true := by
  rw [List.all_append, a, b]
  rfl

end BatchCube
"""


def number(xs):
    if len(xs) <= 64:
        return '0x' + ''.join('%048x' % (p**3) for p in reversed(xs))
    n = len(xs)//2
    return f'(Nat.add {number(xs[:n])} (Nat.mul (Nat.pow stride {n}) {number(xs[n:])}))'


def numbered_region(i,a,stop,ps):
    n=stop-a
    k=len(ps)
    header=f"theorem region : sliceOK {a} {n} {k} z = true := by"
    if i<263 or i==264:
        return header+" decide +kernel"
    text="""theorem weave {l m n : Nat} {xs ys : List Nat}
    (x : Cubic.giant l m = xs)
    (y : Cubic.giant (l+m) n = ys) : Cubic.giant l (m+n) = xs++ys := by
  rw [← x,← y]
  unfold Cubic.giant
  rw [← List.filter_append,List.range'_append_1]

"""
    chunks=[]
    for start in range(0,k,128):
        end=min(k,start+128)
        lo=ps[start] if start else a
        hi=ps[end] if end<k else stop
        block=ps[start:end]
        text+=f"def vs{start} : List Nat := {block}\n"
        text+=f"theorem cs{start} : Cubic.giant {lo} {hi-lo} = vs{start} := by decide +kernel\n"
        chunks.append(start)
    concat=fold(lambda x,y:f"({x} ++ {y})",[f"vs{j}" for j in chunks])
    expr=fold(lambda x,y:f"(weave {x} {y})",[f"cs{j}" for j in chunks])
    text+=f"theorem enumerated : Cubic.giant {a} {n} = {concat} := {expr}\n\n"
    return text+header+"\n  unfold sliceOK\n  rw [enumerated]\n  decide +kernel"


def single(i, a, stop, ps, ms, width):
    k = len(ps)
    n = stop - a
    packs = [ms[j:j+width] for j in range(0,len(ms),width)]
    rows = '\n'.join(f'theorem test{j} : {x}.all (check {k} odds z) = true := by decide +kernel'
                      for j,x in enumerate(packs))
    parts = fold(lambda x,y: f'({x} ++ {y})', [str(x) for x in packs])
    proof = fold(lambda x,y: f'(both {x} {y})', [f'test{j}' for j in range(len(packs))])
    return f'''import VectorCore

namespace BatchCube.Group{i}
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 400000000

def z : Nat := {number(ps)}

{numbered_region(i,a,stop,ps)}

theorem partition : rightMs {a} = {parts} := by decide +kernel

{rows}

theorem complete : Valid {a} {n} := by
  refine ⟨{k},z,region,?_⟩
  rw [partition]
  exact {proof}

end BatchCube.Group{i}
'''


def generate(directory, limit=None, width=3):
    bits = primes()
    odd = [x for x in range(3,3001) if bits[x]]
    big = [x for x in range(THRESHOLD,STOP) if bits[x]]
    coeffs = ast.literal_eval((directory / 'MidCheck.lean').read_text().split(
        'def coeffs : List Nat := ')[1].splitlines()[0])
    (directory/'VectorCore.lean').write_text(core(odd))
    rows = []
    total = 0
    amount = 0
    for j in range(0,len(big),LANES):
        i = j // LANES
        if limit is not None and i >= limit:
            break
        a = big[j] if j else THRESHOLD
        end = big[j+LANES] if j+LANES < len(big) else STOP
        ps = big[j:j+LANES]
        ms = [m for m in coeffs if a**3*m <= LIMIT]
        assert 0 < len(ps) <= 8192 and a < end <= 2*a
        assert ms
        name = f'HugeBlock{i:03}'
        (directory/(name + '.lean')).write_text(single(i, a, end, ps, ms, width))
        rows.append((name,i,a,end))
        total += len(ms)*len(ps)
        amount += len(ms)
    if limit is not None:
        return
    imports = ''.join(f'import {name}\n' for name,*_ in rows)
    proof = fold(lambda x,y:f'(join {x}\n    {y})', [
        f'(valid Group{i}.complete)' for _,i,_,_ in rows])
    (directory/'HugeFinish.lean').write_text(imports + f'''import VectorProof
import ThreeConclusion

namespace BatchCube
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

theorem regionAll : Ready {THRESHOLD} {STOP} :=
  {proof}

theorem complete : Cubic.allHuge = true := by
  rw [Cubic.allHuge, List.all_eq_true]
  intro p hp
  obtain ⟨i,hi,eq⟩ := List.mem_range'.mp (List.mem_filter.mp hp).1
  exact regionAll p hp (by omega) (by omega)

end BatchCube
''')
    print(len(big), 'bases', len(rows), 'blocks', amount, 'vectors', total, 'slots')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder",type=Path)
    parser.add_argument("--limit",type=int)
    parser.add_argument("--width",type=int,default=3)
    arg = parser.parse_args()
    generate(arg.folder, arg.limit, arg.width)
