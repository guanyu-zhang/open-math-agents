"""Partition the largest two odd cube bases into contiguous intervals.
The estimates are scheduling hints. Coverage and all arithmetic are checked in Lean.
"""
from bisect import bisect_left
from functools import lru_cache
from pathlib import Path
import sys
from high_blocks import tree, sieve

TOP = 15629706728408103441375
THRESHOLD = 7800000
SPLIT = 600000
BOUND = 9000000


@lru_cache(maxsize=1)
def primes():
    b = sieve()
    ps = [i for i in range(3,529412) if b[i]]
    return ps,ps[:bisect_left(ps,3001)]


def edge(q):
    return max(q + 1, (SPLIT-1)//q + 1)


def upper(q):
    return (BOUND-1)//q + 1


def triples(q, cap=1500, filecap=61000):
    """Only three selected bases are needed when p*q is at least SPLIT."""
    ps,qs = primes()
    n = bisect_left(qs,q)
    assert qs[n] == q and n >= 5
    pieces = []
    start = edge(q)
    for b in [3001,upper(q)]:
        if b <= start:
            continue
        a = start
        weight = 0
        for p in ps[bisect_left(ps,start):bisect_left(ps,b)]:
            x = p*q
            extra = 0
            # Estimate the number of nonempty packed blocks.
            for j in range(4,n):
                m = x*qs[j]
                if m >= 750000000:
                    break
                e = TOP/(m**3)
                extra += min(1,126*e)*(1+int(e))*(j+2)
            cost = 5+(n-4)+int(0.55*extra)
            if weight and weight+cost > cap:
                pieces.append((a,p,weight))
                weight = 0
                a = p
            weight += cost
        pieces.append((a,b,weight))
        start = b
    batches = []
    budget = 0
    batch = []
    for a,b,w in pieces:
        if batch and budget+w > filecap:
            batches.append(batch)
            batch = []
            budget = 0
        batch.append((a,b,w))
        budget += w
    if batch:
        batches.append(batch)
    return batches


def emit(q, batchid, pieces):
    name = f'Outer{q}Block{batchid}'
    src = f'''import FanForge
import FanTables
namespace Fan.{name}
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000000
set_option Elab.async false

'''
    proof = []
    for i,(l,r,_) in enumerate(pieces):
        src += f'''def task{i} := workRows {q} {l} {r} {THRESHOLD}
theorem part{i} : area {q} {l} {r} :=
  section_ok assembled (by decide) task{i} (by decide +kernel)

'''
        proof.append(f'part{i}')
    body = tree(lambda x,y:f'(glue {x} {y})',proof)
    lo,hi = pieces[0][0],pieces[-1][1]
    src += f'''theorem certified : area {q} {lo} {hi} :=
  {body}
end Fan.{name}
#print axioms Fan.{name}.certified
'''
    if q < 1900:
        src = src.replace('import FanForge\nimport FanTables','import FanFirst')
        src = src.replace('workRows ','tripleRows ').replace(f' {THRESHOLD}\n','\n')
        src = src.replace('section_ok assembled','Count.zone')
    return name,src


def outer_plan(root):
    ps,qs = primes()
    todo = []
    for q in reversed(qs[5:]):
        for j,batch in enumerate(triples(q)):
            name,src = emit(q,j,batch)
            path = root/f'{name}.lean'
            if not path.exists() or path.read_text() != src:
                path.write_text(src)
            todo.append((name,len(batch),sum(w for _,_,w in batch)))
    (root/'outer.tasks').write_text(''.join(f'{n} {k} {w}\n' for n,k,w in todo))
    print('outer',len(todo),sum(k for _,k,_ in todo),sum(w for _,_,w in todo))


if __name__ == '__main__':
    outer_plan(Path(sys.argv[1]))
