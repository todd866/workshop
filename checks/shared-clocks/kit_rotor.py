"""Closed reversible path of cyclic link registers and a travelling bit."""
from fractions import Fraction as F
from itertools import product
from math import prod, isqrt, log2

def signs(x,root):
    s=[root]
    for v in x:
        s.append(s[-1]^(v==0))
    return tuple(s)

def sweep(p,x,s,reverse=False):
    x,s=list(x),list(s)
    c=0
    if not reverse:
        c^=x[0]==p[0]-1
        for i,m in enumerate(p):
            s[i]^=c
            c^=x[i]==0
            x[i]=(x[i]+1)%m
            c^=x[i]==0
        s[-1]^=c
        for i in reversed(range(len(p))):
            c^=(x[i]==0)^(x[i]==1)
        c^=x[0]==0
    else:
        c^=x[0]==0
        for i in range(len(p)):
            c^=(x[i]==0)^(x[i]==1)
        s[-1]^=c
        for i in reversed(range(len(p))):
            c^=x[i]==0
            x[i]=(x[i]-1)%p[i]
            c^=x[i]==0
            s[i]^=c
        c^=x[0]==p[0]-1
    assert c==0 and tuple(s)==signs(x,s[0])
    return tuple(x),tuple(s)

def orbit(p):
    x=(0,)*len(p)
    s=signs(x,0)
    seen=set()
    agreed=stable=0
    for _ in range(2*prod(p)):
        assert (x,s) not in seen
        seen.add((x,s))
        y,t=sweep(p,x,s)
        assert sweep(p,y,t,True)==(x,s)
        if all(x):
            agreed+=1
            stable+=t==s
        x,s=y,t
    assert x==(0,)*len(p) and s[0]==0
    assert agreed==2*prod(m-1 for m in p)
    assert stable==2*prod(m-2 for m in p)
    print(p,len(seen),agreed,stable)

if __name__=='__main__':
    for p in [(3,5,7),(9,25,49),(5,7,9,11)]:
        orbit(p)
    for p in [(3,3,3),(4,6,8)]:
        for x in product(*(range(m) for m in p)):
            for root in (0,1):
                s=signs(x,root)
                assert sweep(p,*sweep(p,x,s),True)==(x,s)
    assert not any(all((x+k)%3 for x in (0,1,2)) for k in range(3))
    p=tuple(x for x in range(513,3000) if all(x%i for i in range(2,isqrt(x)+1)))[:255]
    assert (len(p),min(p),max(p))==(255,521,2377)
    x=tuple((-i)%m for i,m in enumerate(p))
    s=signs(x,1)
    for k in range(521):
        assert all(x)==(k>=255)
        x,s=sweep(p,x,s)
    total,good,stable=(prod(m-j for m in p) for j in range(3))
    assert 2**2639<good<total<2**2640
    assert F(807,1000)<F(good,total)<F(808,1000)
    print("log2 all and aligned tags",log2(total),log2(good))
    print("agreement and conditional persistence",float(F(good,total)),float(F(stable,good)))
