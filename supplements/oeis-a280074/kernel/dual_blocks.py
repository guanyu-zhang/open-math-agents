"""Packed checks when the second largest cube base is small."""
from pathlib import Path
import os,subprocess,tempfile
from bisect import bisect_left
from functools import lru_cache
from high_blocks import sieve,tree,pack

TOP=15629706728408103441375
MIN=9000000
STOP=1200001


@lru_cache(maxsize=1)
def plan():
    bits=sieve()
    ps=[p for p in range(3001,STOP) if bits[p]]
    qs=[p for p in range(3,3001) if bits[p]]
    bands=[]
    cases=[]
    i=0
    a=3001
    while a<STOP:
        n=160 if a<7500 else 320 if a<15000 else 640 if a<33000 else 1100 if a<80000 else 2000 if a<240000 else 3200
        row=ps[i:i+n]
        k=len(row)
        e=ps[i+k] if i+k<len(ps) else STOP
        j0=len(bands)
        lo=1+(MIN-1)//(e-1)
        blocks=[]
        part=[]
        budget=0
        x=lo
        for idx in range(bisect_left(qs,lo),len(qs)):
            q=qs[idx]
            # Number of eligible translates for the smallest prime in a band.
            count=min(22,1+TOP//(a*q)**3)
            burden=k*count*(idx+1)
            split=burden>525000
            weight=44+9*int(split)+k/55+min(1,k*TOP/(a*q)**3)*burden/4200
            if part and (budget+weight>41000 or k*(1+len(part))>585000):
                block=len(cases)
                cases.append((j0,x,q,part))
                blocks.append(block)
                x=q
                part=[]
                budget=0
            part.append((q,split))
            budget+=weight
        if part:
            blocks.append(len(cases))
            cases.append((j0,x,3001,part))
        assert blocks
        bands.append((a,e,row,lo,blocks))
        a=e
        i+=k
    return bands,cases


def split_stem(j,bands):
    a,e,v,*_=bands[j]
    assert len(v)==3200
    s=f'''import DualCut
    namespace Dual.Sector{j}
    open BigPair
    set_option Elab.async false
    set_option maxRecDepth 200000
    set_option exponentiation.threshold 2000
    set_option maxHeartbeats 300000000
    '''
    U=[]
    for i in range(0,len(v),400):
     p=v[i:i+400];l=v[i];r=v[i+400] if i+400<len(v) else e
     s+=f'''
    def z{i} : Nat := {pack(p)}
    theorem h{i} : Prefix 400 {l} {r-l} z{i} := by
      unfold Prefix
      dsimp only
      decide +kernel
    #print axioms h{i}
    '''
     U.append((f'h{i}',f'z{i}',400))
    def join(x,y):
     return (f'(mergePrefix {x[0]} {y[0]})',f'({x[1]}+radix^{x[2]}*{y[1]})',x[2]+y[2])
    pf,val,_=tree(join,U)
    s+=f'''def z : Nat := {val}
    theorem keys : Prefix {len(v)} {a} {e-a} z :=
      {pf}
    end Dual.Sector{j}
    #print axioms Dual.Sector{j}.keys
    '''
    return s


def stem(j,bands):
    if 32 <= j <= 42:
        return split_stem(j,bands)
    a,e,ps,*_=bands[j]
    return f'''import HighSummary
namespace Dual.Sector{j}
open BigPair
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 300000000
def z : Nat := {pack(ps)}

theorem keys : Prefix {len(ps)} {a} {e-a} z := by
  unfold Prefix
  dsimp only
  decide +kernel
end Dual.Sector{j}
'''


def panel(i,bands,cases):
    j,l,r,part=cases[i]
    a,e,ps,*_=bands[j]
    k=len(ps)
    codes=[]
    tables=[]
    s=f'''import DualRows
import HighLoader
import DualStem{j}

namespace Dual.Sector{j}.Part{i}
open BigPair Second
set_option Elab.async false
set_option maxRecDepth 300000
set_option maxHeartbeats 600000000

'''
    # Bound the memory of individual kernel reductions on dense panels.
    for v,(q,split) in enumerate(part):
        tag=f'p{q}'
        t=f'{k} z {q} data{v}'
        s+=f'def data{v} := packedRow {i} {k} {v}\n'
        if split or i in {4,5,6,8,9}:
            s+=f'theorem base{v} : baseTest {t} = true := by decide +kernel\n'
            for j1 in range(1,8):
                s+=f'theorem step{v}_{j1} : single {t} {j1} = true := by decide +kernel\n'
            steps=' '.join(f'step{v}_{x}' for x in range(1,8))
            proof=f'bySteps data{v} base{v} {steps}'
        else:
            proof=f'direct data{v} (by decide +kernel)'
        s+=f'theorem {tag} : RowProof {k} z [{q}] := {proof}\n\n'
        codes.append(tag)
        tables.append(f'[{q}]')
    full=tree(lambda x,y:f'({x} ++ {y})',tables)
    join=tree(lambda x,y:f'(mergeRows {x} {y})',codes)
    s+=f'''def list : List ℕ := {full}
theorem columns_ok : subset {l} {r} = list := by decide +kernel
theorem covers : RowProof {k} z list :=
  {join}
theorem checked : Rect {a} {e} {l} {r} :=
  panel keys (by decide) columns_ok covers

end Dual.Sector{j}.Part{i}
#print axioms Dual.Sector{j}.Part{i}.checked
'''
    print('panel',i,j,a,e,l,r,k,len(part),sum(t for _,t in part),flush=True)
    if i in {6,8,9} or (i==4 and l>=1931):
        s=(s.replace('import DualRows','import DualRapid')
             .replace(' : single ',' : Rapid.single ')
             .replace(':= bySteps ',':= Rapid.bySteps ')
             .replace(':= direct ',':= Rapid.direct '))
    return s


def final(bands,cases):
    s=''.join(f'import DualPanel{i}\n' for i in range(len(cases)))
    s+='\nnamespace Dual\nopen Second\nset_option maxHeartbeats 100000000\nset_option maxRecDepth 200000\n'
    rows=[]
    for j,(a,e,_,lo,blocks) in enumerate(bands):
        terms=[f'(empty (a:={a}) (b:={e}) (l:=3) (r:={lo}) (by decide))']
        terms.extend(f'Sector{j}.Part{i}.checked' for i in blocks)
        proof=tree(lambda x,y:f'(horizontal {x} {y})',terms)
        s+=f'\ntheorem band{j} : Rect {a} {e} 3 3001 :=\n  {proof}\n'
        rows.append(f'band{j}')
    proof=tree(lambda x,y:f'(vertical {x} {y})',rows)
    return s+f'''
theorem complete : Rect 3001 1200001 3 3001 :=
  {proof}

theorem everyPair : ∀ p ∈ Cubic.medium, ∀ q ∈ Cubic.small, 9000000 ≤ p*q → Second.Good p q :=
  finished complete

end Dual
#print axioms Dual.everyPair
'''


def run(root,job):
    root=Path(root).resolve()
    env=dict(os.environ)
    env['LEAN_PATH']=os.pathsep.join([str(root)]+[str(Path(p).resolve()) for p in
                                      env['LEAN_PATH'].split(os.pathsep) if p])
    bands,cases=plan()
    def compile_one(folder,name,body):
        src=folder/(name+'.lean')
        src.write_text(body)
        cmd=['lean','-j1','-s262144','-M4400','-DautoImplicit=false','-DrelaxedAutoImplicit=false']
        subprocess.run(cmd+['-o',str(root/(name+'.olean')),name+'.lean'],env=env,cwd=folder,check=True)
        if root!=folder:
            src.replace(root/src.name)
    if job=='Finish':
        (root/'DualFinish.lean').write_text(final(bands,cases))
    elif job.startswith('Stem'):
        compile_one(root,'Dual'+job,stem(int(job[4:]),bands))
    else:
        i=int(job)
        j,l,r,xs=cases[i]
        a,b,ps,*_=bands[j]
        def section(lo,hi,rows,name,key):
            sub=list(cases)
            sub[i]=(j,lo,hi,rows)
            with tempfile.TemporaryDirectory(dir=root) as tmp:
                f=Path(tmp)
                subprocess.run([str(root/'dgen'),str(i),*map(str,(a,b,lo,hi))],
                               env=env,cwd=f,check=True)
                assert (f/f'HP{i}.bin').stat().st_size==24*len(rows)*len(ps)
                src=panel(i,bands,sub).replace(f'Part{i}',key)
                compile_one(f,name,src)
        if i not in {4,5,6,8,9}:
            section(l,r,xs,f'DualPanel{i}',f'Part{i}')
        else:
            index=[]
            imports=[]
            width=22
            for n,start in enumerate(range(0,len(xs),width)):
                end=min(start+width,len(xs))
                lo=l if start==0 else xs[start][0]
                hi=r if end==len(xs) else xs[end][0]
                key=f'Cut{i}_{n}'
                section(lo,hi,xs[start:end],'Dual'+key,key)
                imports.append(f'import Dual{key}\n')
                index.append(key+'.checked')
            expr=tree(lambda x,y:f'(horizontal {x} {y})',index)
            body=''.join(imports)+f'''
namespace Dual.Sector{j}.Part{i}
open Second
theorem checked : Rect {a} {b} {l} {r} :=
  {expr}
end Dual.Sector{j}.Part{i}
#print axioms Dual.Sector{j}.Part{i}.checked
'''
            compile_one(root,f'DualPanel{i}',body)


if __name__=='__main__':
    from sys import argv
    run(argv[1],argv[2])
