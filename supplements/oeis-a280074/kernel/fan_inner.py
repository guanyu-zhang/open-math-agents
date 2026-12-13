"""Write the proofs for p*q below 600000. Sizes only guide partitioning."""
from fan_blocks import primes, TOP, THRESHOLD, edge, upper, triples, tree
from fan_plan import result, panels
from math import prod
from pathlib import Path
from bisect import bisect_left
import sys

P,S=primes()
HEADER="""namespace Fan.{name}
set_option maxHeartbeats 2000000000
set_option maxRecDepth 400000
set_option Elab.async false

"""


def code(ps):
    return f'{len(ps)} {sum(p*1000000**j for j,p in enumerate(ps))}'


def inv(ps):
    d=prod(ps)**3
    return sum(pow(d//p**3,-1,p**3)<<(64*j) for j,p in enumerate(ps))


def join(op,es):
    return tree(lambda x,y: f'({op} {x}\n    {y})',es)


def extension():
    """One plate needs a trial divisor limit above 8,638,627.
    Extend the consecutive product and repeat the series proof with this check.
    """
    text="""namespace SkipD
open Cubic
set_option maxHeartbeats 1200000000
set_option maxRecDepth 150000
set_option Elab.async false

"""
    proof="holds_prod3"
    factors="prod3"
    stop=8638627
    for k in range(32,42):
        new=stop+2**18
        text+=f"def r{k} := wideValue 14 {stop}\n"
        text+=f"theorem h{k} : holds r{k} {stop} {new} := build (k:=14) (by decide +kernel)\n"
        proof=f"(chain {proof} h{k})"
        factors+=f"*r{k}"
        stop=new
    assert stop==11260067
    text+=f"\ndef prod4 := {factors}\ntheorem holds_prod4 : holds prod4 250019 {stop} := {proof}\n"
    text+="""
def trial (t : ℕ) : Bool :=
  let M := PowerFour.largeProduct
  let u := t / Nat.gcd t M
  let b := Nat.gcd u M
  let v := u / b
  let c := Nat.gcd v M
  let r := v / c
  c%b == 0 && check r prod4 11260067 && Nat.gcd r M == 1 && nonSquare r

theorem trial_ok {t : ℕ} (h : trial t = true) :
    noTwo PowerFour.largeProduct 250018 25100000 t = true := by
  simp only [trial,noTwo,Bool.and_eq_true] at *
  exact ⟨⟨⟨h.1.1.1,ok holds_prod4 (by decide) h.1.1.2⟩,h.1.2⟩,h.2⟩

def supplement (n : ℕ) := extra n || trial (n+3)

theorem supplement_ok {n : ℕ} (h : supplement n = true) : reject n = true := by
  rw [supplement,Bool.or_eq_true] at h
  rcases h with g|g
  · exact extra_ok g
  rw [reject,Bool.or_eq_true,List.any_eq_true]
  exact .inr ⟨3,by decide,trial_ok g⟩

end SkipD
#print axioms SkipD.holds_prod4
"""
    src=Path(__file__).with_name('FanExtended.lean').read_text()
    src=src[src.index('namespace Fan.Extended'):]
    return text+src.replace('Fan.Extended','Fan.LongTrial').replace('SkipD.extra','SkipD.supplement')+'\n'


def publish(root,name,deps,body,final):
    source=''.join(f'import {n}\n' for n in sorted(deps))+HEADER.format(name=name)+body
    source+=f'\nend Fan.{name}\n#print axioms Fan.{name}.{final}\n'
    if name=='FanEnd1336Set0':
        target='plate7_1 8 4 := Extended.faster'
        assert source.count(target)==1
        source=source.replace(target,'plate7_1 8 4 := LongTrial.faster')
        source=source.replace('namespace Fan.'+name,extension()+'namespace Fan.'+name,1)
    path=root/(name+'.lean')
    if not path.exists() or path.read_text()!=source:
        path.write_text(source)


def split_by(items,maxcost):
    block=[]
    w=0
    for x in items:
        if block and w+x[-1] > maxcost:
            yield block
            block=[]
            w=0
        block.append(x)
        w+=x[-1]
    if block:
        yield block


def heavier(s,ps,i):
    d=len(ps)
    if d==7:
        return True
    return s>2.25 and d>=5


class Library:
    def __init__(self,root):
        self.root=root
        self.work={'parts':[],'leaves':[],'rows':[],'sectors':[],'fragments':[]}
        self.next=0
        self.counts={5:0,6:0,7:0}
        self.boxes={}

    def large(self,ps,n,cost):
        """Separate consecutive translates if one position table is expensive."""
        d=len(ps)
        name=f'FanEnd{self.next}'
        self.next+=1
        m=TOP//prod(ps)**3+1
        rs='[]' if d==7 else f'(bin {n})'
        data=inv(ps)
        k=panels[d]
        decls=[]
        for j in range(k):
            plate=f'plate{d}_{j}'
            expr=f'rangeSafe {ps} {rs} [{plate}]'
            body=''
            if d==7 and m>4:
                pts=[]
                for start in range(0,m,4):
                    size=min(4,m-start)
                    idx=f'b{j}_{start}'
                    body+=f'theorem {idx} : sequence {ps} {rs} {data} {plate} {start} {size} := Extended.faster (by decide +kernel)\n'
                    pts.append((start,size,idx))
                def pair(a,b):
                    nonlocal body
                    pos,x,left=a
                    pos2,y,right=b
                    assert pos+x==pos2
                    name=f'pair{j}_{pos}_{x+y}'
                    body+=f'theorem {name} : sequence {ps} {rs} {data} {plate} {pos} {x+y} :=\n'
                    body+=f'  addSeries (off:={pos}) (n:={x}) (k:={y}) {left} {right}\n'
                    return pos,x+y,name
                _,_,whole=tree(pair,pts)
                proof=f'finish_series (bits:={data}) (by decide +kernel) (by decide +kernel) {whole}' 
            else:
                proof=f'Extended.piece {data} (by decide +kernel) (by decide +kernel) (by decide +kernel)'
            body+=f'theorem part{j} : {expr} :=\n  {proof}\n'
            decls.append((j,body,m if d==7 else 1))
        maxsteps=180 if d==7 else 56
        deps={'FanSeries'}
        packs=list(split_by(decls,maxsteps))
        if d==7:
            intro='widen (by decide) (finish_parts (by simp [boundedRest]) (by decide) (by decide) '
            closing=')'
        else:
            intro=f'finish_parts (bin_bd {n}) (by decide) (by decide) '
            closing=''
        for no,pack in enumerate(packs):
            section=f'{name}Set{no}'
            subset=','.join(f'plate{d}_{j}' for j,_,_ in pack)
            proof=join("merge",[f'part{j}' for j,_,_ in pack])
            body='\n'.join(src for _,src,_ in pack)
            body+=f'\ntheorem result : rangeSafe {ps} {rs} [{subset}] :=\n  {proof}\n'
            weight=sum(w for _,_,w in pack)
            if len(packs)==1:
                # Amortize the cost of opening Mathlib over several complete checks.
                no=self.counts[d]//{5:8,6:6,7:1}[d]
                self.counts[d]+=1
                box=f'Bundle{d}_{no}'
                done=intro+'result'+closing
                body+=f'\ntheorem verified : safe {ps} (bin {n}) :=\n  {done}\n'
                text=f'namespace {name}\n{body}\nend {name}\n'
                self.boxes.setdefault((d,box),[]).append((name,text,weight))
                return f'{box}.{name}'
            publish(self.root,section,{'FanExtended'},body,'result')
            deps.add(section)
            self.work['parts'].append((section,d,weight))
        parts=[f'{name}Set{j}.result' for j in range(len(packs))]
        done=intro+join('merge',parts)+closing
        body=f'theorem verified : safe {ps} (bin {n}) :=\n  {done}\n'
        publish(self.root,name,deps,body,'verified')
        self.work['leaves'].append((name,d,m))
        return name

    def finish(self):
        for (d,box),blocks in self.boxes.items():
            body='\n'.join(t for _,t,_ in blocks)
            publish(self.root,box,{'FanExtended'},body,blocks[-1][0]+'.verified')
            self.work['parts'].append((box,d,sum(w for _,_,w in blocks)))
        for key,tasks in self.work.items():
            (self.root/f'inner_{key}.tasks').write_text(''.join(f'{n} {d} {w}\n' for n,d,w in tasks))
            print(key,len(tasks),round(sum(w for _,_,w in tasks),1),flush=True)


def analyze(p,i,d):
    children=[]
    value=0.
    for j in reversed(range(7-d,i)):
        v=p*S[j]
        if d==7 or v>=THRESHOLD:
            w,_=result(d,v,j)
            xs=None
        else:
            w,xs=analyze(v,j,d+1)
        children.append((j,xs,w))
        value+=w
    return value,children


class Proof:
    def __init__(self,lib):
        self.lib=lib
        self.deps={'FanMore'}
        self.body=[]
        self.pending=[]

    def node(self,ps,i,xs,w):
        d=len(ps)
        if xs is None:
            name=self.lib.large(ps,i,w)
            self.deps.add(name.split('.')[0])
            return f'{name}.verified'
        if not xs:
            return '(closed (by decide))'
        if w<=2.25:
            term=f'Extended.nested (bin_bd {i}) (by decide) (by decide) (rowScript {code(ps)} {i}) (by decide +kernel)'
        elif xs[0][1] is None and not heavier(xs[0][2],ps+[S[i-1]],i-1):
            count=0
            wt=0.
            for j,src,t in xs:
                if src is not None or count and wt+t>2.25:
                    break
                count+=1
                wt+=t
            assert count>0
            tail=self.node(ps,i-count,xs[count:],w-wt)
            term=(f'jump (n:={count}) (by decide +kernel) (Extended.start (bin_bd {i}) (by decide) (by decide) '
                  f'(rowBits {code(ps)} {i} {count}) (by decide +kernel)) {tail}')
        else:
            j,sub,u=xs[0]
            assert j==i-1
            left=self.node(ps+[S[j]],j,sub,u)
            right=self.node(ps,j,xs[1:],w-u)
            term=f'move (p:={S[j]}) (by decide +kernel) {left} {right}'
        name=f'h{len(self.body)}'
        self.body.append(f'theorem {name} : safe {ps} (bin {i}) :=\n  {term}\n')
        return name

    def segment(self,q,l,r,roots):
        key=f's{len(self.pending)}'
        if len(roots)==1 and roots[0][1]>2.25:
            p,w,xs=roots[0]
            i=bisect_left(S,q)
            expr=self.node([p,q],i,xs,w)
            proof=(f'byEntry (p:={p}) (by decide) (by decide +kernel) '
                   f'(byIndex (i:={i}) (by decide +kernel) {expr})')
        else:
            self.body.append(f'def t{key} := workRows {q} {l} {r} {THRESHOLD}\n')
            proof=f'Extended.section_ok (by decide) t{key} (by decide +kernel)'
        self.body.append(f'theorem {key} : area {q} {l} {r} :=\n  {proof}\n')
        self.pending.append(key)

    def batch(self,q,no,items,fragment=None):
        name=f'Inner{q}Block{no}'
        a,b=items[0][0],items[-1][1]
        if fragment is not None:
            name+=f'Cut{fragment}'
        if fragment is None and (q,no) in {(19,23),(29,18),(37,15),(41,13)}:
            width = 18 if (q,no) in {(19,23),(29,18),(37,15)} else 8
            for i,group in enumerate(split_by(items,width)):
                if (q,no,i)==(19,23,2):
                    assert len(group)==8
                    pieces=[('2A',group[:5]),('2B',group[5:6]),('2C',group[6:])]
                else:
                    pieces=[(str(i),group)]
                for key,part in pieces:
                    cut=Proof(self.lib).batch(q,no,part,key)
                    self.deps.add(cut)
                    self.pending.append(cut+'.certified')
        else:
            for l,r,roots,_ in items:
                self.segment(q,l,r,roots)
        proof=join('glue',self.pending)
        body='\n'.join(self.body)+f'\ntheorem certified : area {q} {a} {b} :=\n  {proof}\n'
        publish(self.lib.root,name,self.deps,body,'certified')
        self.lib.work['rows' if fragment is None else 'fragments'].append((name,len(self.deps)-1,round(sum(w for _,_,_,w in items),3)))
        return name


def inside(q,i):
    l=q+1
    items=[]
    for r in [min(edge(q),3001),edge(q)]:
        if r<=l:
            continue
        start=l
        group=[]
        wt=0.
        for p in P[bisect_left(P,l):bisect_left(P,r)]:
            w,ch=analyze(p*q,i,3)
            if group and wt+w>2.25:
                items.append((start,p,group,wt))
                group=[]
                wt=0.
                start=p
            group.append((p,w,ch))
            wt+=w
        items.append((start,r,group,wt))
        l=r
    return items


def sector(lib,q,i):
    batches=inside(q,i)
    blocks=[]
    for no,items in enumerate(split_by(batches,140)):
        blocks.append(Proof(lib).batch(q,no,items))
    blocks.extend(f'Outer{q}Block{j}' for j in range(len(triples(q))))
    proof=join('glue',[b+'.certified' for b in blocks])
    name=f'Sector{q}'
    text=f'theorem verified : fixed {q} :=\n  {proof}\n'
    publish(lib.root,name,{'FanRange'}|set(blocks),text,'verified')
    lib.work['sectors'].append((name,len(blocks),1))


def build(root,only=None):
    lib=Library(root)
    for i in reversed(range(5,len(S))):
        if only is None or S[i] in only:
            sector(lib,S[i],i)
    lib.finish()


if __name__=='__main__':
    build(Path(sys.argv[1]),[int(q) for q in sys.argv[2:]] or None)
