"""Realize the rectangles left by the large-product test."""
from pathlib import Path
import os
import subprocess
import tempfile
import high_blocks as high

RANGES = [(3001,4100,4100,6),(4100,6100,6100,16),(6100,10000,10000,52),
          (10000,15000,15000,165),(15000,23000,23000,465),(23000,32000,32000,1050)]
RANGES += [(h,e,cells[0][1],6000) for _,h,e,cells in high.strips() if cells[0][1] > 3001]


def groups(a,b,ps,n):
    assert ps
    for i in range(0,len(ps),n):
        yield (ps[i] if i else a), (ps[i+n] if i+n < len(ps) else b), ps[i:i+n]


def plan():
    bs = high.sieve()
    res = []
    for t,(a,b,f,width) in enumerate(RANGES):
        pbase = [p for p in range(a,b) if bs[p]]
        qbase = [q for q in range(3001,f) if bs[q]]
        for j,(pa,pb,ps) in enumerate(groups(a,b,pbase,width)):
            amt = max(1,245000//len(ps))
            for k,(qa,qb,qs) in enumerate(groups(3001,f,qbase,amt)):
                res.append((t,j,k,pa,pb,qa,qb,ps,qs))
    return res


def write_to(f,id,job):
    t,j,k,a,b,l,r,ps,qs=job
    n=len(ps)
    assert n<=8192 and len(qs)*n*8==(f/f'NR{id}.bin').stat().st_size
    s=f'''import NearLoader
import NearCover

namespace Near.Patch{id}

set_option Elab.async false
set_option maxHeartbeats 400000000
set_option maxRecDepth 300000

def ps : List ℕ := {ps}

theorem bases : BigPair.columns {a} {b-a} = ps := by decide +kernel

'''
    tags=[]
    ix=0
    while ix < len(qs):
        hits = 14*15629706728408103441375*n//(a*qs[ix])**3
        size = max(1,min(16,2300//n,1400//max(1,hits),len(qs)-ix))
        values = qs[ix:ix+size]
        codes = ', '.join(f'nearRow {id} {n} {j}' for j in range(ix,ix+size))
        s+=f'''def qs{ix} : List ℕ := {values}
theorem valid{ix} : rows ps qs{ix} := ofRows [{codes}] (by decide +kernel)

'''
        tags.append(ix)
        ix+=size
    qs_expr=high.tree(lambda x,y:f'({x} ++ {y})',[f'qs{i}' for i in tags])
    rs_expr=high.tree(lambda x,y:f'(glue {x} {y})',[f'valid{i}' for i in tags])
    s+=f'''def allQ : List ℕ := {qs_expr}

theorem table : BigPair.columns {l} {r-l} = allQ := by decide +kernel
theorem passed : rows ps allQ :=
  {rs_expr}
theorem checked : Area {a} {b} {l} {r} :=
  check_area (by decide) bases table (asCover passed)

end Near.Patch{id}

#print axioms Near.Patch{id}.checked
'''
    (f/f'Patch{id}.lean').write_text(s)
    print('Patch',id,a,b,l,r,n,len(qs),len(tags),flush=True)


def run(root,id):
    path=Path(root).resolve()
    env=dict(os.environ)
    env['LEAN_PATH']=os.pathsep.join([str(path)]+[str(Path(p).resolve()) for p in
                                      env['LEAN_PATH'].split(os.pathsep) if p])
    job=plan()[id]
    name=f'Patch{id}'
    with tempfile.TemporaryDirectory(dir=path) as folder:
        f=Path(folder)
        subprocess.run([str(path/'ngen'),str(id),*map(str,job[3:7])],env=env,cwd=f,check=True)
        write_to(f,id,job)
        cmd=['lean','-j1','-s262144','-M3900','-DautoImplicit=false','-DrelaxedAutoImplicit=false']
        subprocess.run(cmd+['-o',str(path/(name+'.olean')),name+'.lean'],env=env,cwd=f,check=True)
        (f/(name+'.lean')).replace(path/(name+'.lean'))


if __name__=='__main__':
    from sys import argv
    run(argv[1],int(argv[2]))
