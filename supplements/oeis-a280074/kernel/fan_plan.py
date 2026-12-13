from fan_blocks import *
from bisect import bisect_left
from collections import Counter
from math import prod

cards = (0,0,0,126,840,4200,15120,35280)
panels = (0,0,0,1,1,8,56,56)

def result(d,v,j):
    n=TOP/v**3
    k=cards[d]
    size=k/panels[d]
    steps=panels[d]*min(1,n*size)*(1+int(n))
    hits=(1+int(n))*min(size,n*size)*panels[d] if n<1 else n*k
    if d==7:
        weight=0.005*steps+hits/1000
    else:
        weight=0.002*panels[d]+(0.001+size/2000000)*steps*j + hits*[0,0,0,0,2e-6,1.5e-5,1.2e-4][d]
    return weight,hits

def numbers():
 p,qs=primes()
 cnt=Counter()
 def go(d,v,i):
    r=0.
    for j in reversed(range(7-d,i)):
        m=v*qs[j]
        if d==7 or m >= THRESHOLD:
            w,n=result(d,m,j)
            cnt[d,'total']+=1
            cnt[d,'weight']+=w
            cnt[d,'max']=max(cnt[d,'max'],w)
            cnt[d,'hits']+=n
            if w>8:cnt[d,'heavy']+=1
            if w>24:cnt[d,'large']+=1
            if w>50:cnt[d,'big']+=1
        else:
            w=go(d+1,m,j)
        r+=w
    if r>8:cnt[d,'rows']+=1
    if r>24:cnt[d,'cost']+=1
    if r>50:cnt[d,'upper']+=1
    return r
 for i,q in enumerate(qs[5:],5):
    for x in p[i+1:bisect_left(p,edge(q))]:
        cnt[0,'roots']+=1
        go(3,x*q,i)
 print('roots',cnt[0,'roots'])
 for d in range(3,8):
    print(d,{k:round(v,1) for (t,k),v in cnt.items() if t==d})
if __name__=='__main__':numbers()
