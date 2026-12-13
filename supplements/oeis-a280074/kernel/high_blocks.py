"""Generate kernel proofs for rectangles of cubic prime divisors."""
import argparse
from ast import literal_eval
from math import isqrt
from pathlib import Path
import os
import subprocess
import tempfile

FIRST = 32000
STOP = 1200001
HYPER = 1000000000


def tree(op, xs):
    if len(xs) == 1:
        return xs[0]
    mid = len(xs)//2
    return op(tree(op, xs[:mid]), tree(op, xs[mid:]))


def pack(xs):
    if len(xs) <= 48:
        return '0x' + ''.join(f'{p:048x}' for p in reversed(xs))
    n = len(xs)//2
    return f'(Nat.add {pack(xs[:n])} (Nat.mul (Nat.pow radix {n}) {pack(xs[n:])}))'


def strips():
    h = FIRST
    i = 0
    while h < STOP:
        end = min(STOP, h+min(57500,h//5))
        lo = max(3001, (HYPER-1)//h + 1)
        r = end
        cells = []
        while r > lo:
            l = max(lo,r-49500)
            if l-lo < 6000:
                l = lo
            cells.append((i*100+len(cells),l,r))
            r = l
        yield i,h,end,list(reversed(cells))
        h = end
        i += 1


def sieve():
    bits = bytearray(b'\1') * STOP
    for d in range(2,isqrt(STOP-1)+1):
        if bits[d]:
            bits[d*d::d] = bytes((STOP-1-d*d)//d+1)
    return bits


def slope(i,h,end,ps):
    k=len(ps)
    assert 0 < k <= 8192
    return f'''module
public import HighSummary

namespace BigPair.Line{i}
set_option Elab.async false
set_option maxRecDepth 300000
set_option maxHeartbeats 500000000

@[expose] public def z : Nat := {pack(ps)}
public theorem heading : Prefix {k} {h} {end-h} z := by
  unfold Prefix
  dsimp only
  decide +kernel

end BigPair.Line{i}
'''


def part(rows):
    return '[' + ', '.join(f'({q},{xs})' for q,xs in rows) + ']'


def cell(root,item,ps):
    i,h,end,num,l,r = item
    table = (root/f'HP{num}.table').read_text().splitlines()
    assert list(map(int,table[0].split())) == [h,end,l,r]
    assert literal_eval(table[1]) == ps
    qs = [(int(q), literal_eval(xs)) for q,xs in
          (s.split(maxsplit=1) for s in table[2:])]
    k = len(ps)
    assert k*24*((len(qs)+2)//3) == (root/f'HP{num}.bin').stat().st_size
    width = 36
    s = f'''module
public import Line{i}
meta import HighLoader

namespace BigPair.Line{i}.Cell{num}
set_option Elab.async false
set_option maxRecDepth 300000
set_option maxHeartbeats 500000000

'''
    # Join adjacent intervals instead of reducing a single long filter.
    short = num <= 2308 or num == 2313
    if short:
        s += """theorem stitch {l m n : Nat} {a b : List Row}
    (x : a.map Prod.fst = columns l m)
    (y : b.map Prod.fst = columns (l+m) n) :
    (a++b).map Prod.fst = columns l (m+n) := by
  rw [List.map_append,x,y]
  unfold columns
  rw [← List.filter_append,List.range'_append_1]

"""
    tags = []
    for j in range(0,len(qs),width):
        last = min(j+width,len(qs))
        rows = part(qs[j:last])
        codes = ', '.join(f'packedRow {num} {k} {a}' for a in range(j//3,(last+2)//3))
        s += f'''def t{j} : List Row := {rows}
theorem pass{j} : complete {k} {h} z t{j} :=
  checked [{codes}] (by decide +kernel)

'''
        if short:
            u = qs[j][0] if j else l
            v = qs[last][0] if last < len(qs) else r
            s += f"theorem col{j} : t{j}.map Prod.fst = columns {u} {v-u} := by decide +kernel\n"
        tags.append(j)
    head_step = 'decide +kernel'
    if short:
        head_step = 'exact ' + tree(lambda x,y:f'(stitch {x} {y})',[f'col{j}' for j in tags])
    rows = tree(lambda x,y:f'({x} ++ {y})',[f't{j}' for j in tags])
    proof = tree(lambda x,y:f'(merge {x} {y})',[f'pass{j}' for j in tags])
    bad = [(q,xs) for q,xs in qs if xs]
    batches = []
    j = weight = 0
    for p,(_,xs) in enumerate(bad):
        if weight >= 96:
            batches.append(bad[j:p])
            j,weight = p,0
        weight += len(xs)
    batches.append(bad[j:])
    for j,group in enumerate(batches):
        s += f'@[expose] public def exc{j} : List Row := {part(group)}\n'
    exc = tree(lambda x,y:f'({x} ++ {y})',[f'exc{j}' for j in range(len(batches))])
    s += f'''
def entries : List Row := {rows}
@[expose] public def extras : List Row := {exc}
theorem certified : complete {k} {h} z entries :=
  {proof}
public theorem summary : Sheet {k} {h} z {l} {r-l} extras := by
  refine ⟨entries,certified,?_,?_⟩
  · {head_step}
  · decide +kernel
end BigPair.Line{i}.Cell{num}
'''
    (root/f'Cell{num}.lean').write_text(s)
    counts = (len(qs),k*len(qs),sum(len(xs) for _,xs in bad),len(batches))
    print(num,k,*counts,flush=True)
    return counts


def axis(i,h,end,cells,where):
    s = 'import HighCover\n' + ''.join(f'import Cell{n}\n' for n,_,_ in cells)
    s += f'''
namespace BigPair.Line{i}
set_option Elab.async false
set_option maxRecDepth 500000
set_option maxHeartbeats 600000000

'''
    names=[]
    for n,l,r in cells:
        batches = int((where/f'Cell{n}.counts').read_text().split()[-1])
        s += f'namespace Cell{n}\n'
        for j in range(batches):
            s += f'theorem check{j} : exc{j}.all (allowed z) = true := by decide +kernel\n'
        checks = tree(lambda x,y:f'(hold {x} {y})',[f'check{j}' for j in range(batches)])
        s += f'''theorem areaDone : Area {h} {end} {l} {r} :=
  area (by decide) (by decide) heading summary {checks}

end Cell{n}
'''
        names.append(f'Cell{n}.areaDone')
    proof = tree(lambda x,y:f'(horizontal {x} {y})',names)
    s += f'''
theorem band : Area {h} {end} {cells[0][1]} {end} :=
  {proof}

end BigPair.Line{i}
#print axioms BigPair.Line{i}.band
'''
    return s


def all_cells():
    return [(i,h,e,n,l,r) for i,h,e,c in strips() for n,l,r in c]


def run(path,job):
    path=path.resolve()
    env = dict(os.environ)
    env['LEAN_PATH'] = os.pathsep.join([str(path)] + [
        str(Path(p).resolve()) for p in env['LEAN_PATH'].split(os.pathsep) if p])
    cmd = ['lean','-j1','-s262144','-M9600' if job.startswith('Band') else '-M4300','-DautoImplicit=false','-DrelaxedAutoImplicit=false']
    def compile_one(folder,name):
        subprocess.run(cmd+['-o',str(path/(name+'.olean')),name+'.lean'],env=env,cwd=folder,check=True)
    def bases(h,e):
        bits = sieve()
        return [p for p in range(h,e) if bits[p]]
    if job.startswith('Line') or job.startswith('Band'):
        i,h,e,cells = next(t for t in strips() if str(t[0]) == job[4:])
        body = slope(i,h,e,bases(h,e)) if job.startswith('Line') else axis(i,h,e,cells,path)
        (path/(job+'.lean')).write_text(body)
        compile_one(path,job)
    else:
        key = int(job[4:])
        item = next(t for t in all_cells() if t[3]==key)
        i,h,e,n,l,r = item
        with tempfile.TemporaryDirectory(dir=path) as folder:
            f = Path(folder)
            subprocess.run([str(path/'hgen'),str(n),str(h),str(e),str(l),str(r)],env=env,cwd=f,check=True)
            counts = cell(f,item,bases(h,e))
            compile_one(f,job)
            (f/(job+'.lean')).replace(path/(job+'.lean'))
            (path/(job+'.counts')).write_text(' '.join(map(str,counts))+'\n')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder',type=Path)
    parser.add_argument('job')
    a=parser.parse_args()
    run(a.folder,a.job)
