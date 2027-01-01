"""Exact local permutation, visible marginal and finite-cover checks."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import lcm

def fibre(x,i):
    s,t=x
    return s[:i]+s[i+1:],t[:max(0,i-1)]+t[i+1:]

def check(n,a):
    states=[]
    for s in product((0,1),repeat=n):
        for t in product(*(range(a if u==v else 1) for u,v in zip(s,s[1:]))):
            states.append((s,t))
    assert len(states)==2*(1+a)**(n-1)
    assert F(sum(len(set(s))==1 for s,t in states),len(states))==F(a,a+1)**(n-1)
    checked=0
    for i in range(n):
        groups=defaultdict(list)
        for x in states:
            groups[fibre(x,i)].append(x)
        modulus=lcm(*(len(g) for g in groups.values()))
        for group in groups.values():
            m=len(group)
            s=group[0][0]
            neighbours=s[max(0,i-1):i]+s[i+1:i+2]
            rho=F(a**len(neighbours)-1,a**len(neighbours)+1)
            expected=(1-rho)/2+rho*F(sum(neighbours),len(neighbours))
            for j in range(m):
                out=Counter()
                for r in range(modulus):
                    k=(r-j)%m
                    assert (r-k)%m==j
                    out[k]+=1
                assert len(out)==m and set(out.values())=={modulus//m}
                assert F(sum(v*group[k][0][i] for k,v in out.items()),modulus)==expected
                checked+=modulus
    print(n,a,len(states),checked)

def power_upper(x,k):
    # Fixed-point repeated squaring, rounding upward after every product.
    scale=10**18
    u=-(-x.numerator*scale//x.denominator)
    y=scale
    while k:
        if k%2:
            y=-(-y*u//scale)
        u=-(-u*u//scale)
        k//=2
    return F(y,scale)

def retained(n,a):
    # Unnormalised tag law, dropping all branches with a visible flip.
    for order in ((0,2,1,3),(3,2,1,0),(2,2,0,3,1)):
        law={(a-1,)*(n-1):F(1)}
        stay=F(1)
        for i in order:
            incident=[e for e in range(n-1) if i in (e,e+1)]
            m=a**len(incident)+1
            nxt=defaultdict(F)
            for old,w in law.items():
                for values in product(range(a),repeat=len(incident)):
                    t=list(old)
                    for e,v in zip(incident,values):
                        t[e]=v
                    nxt[tuple(t)]+=w/m
            law=nxt
            stay*=F(m-1,m)
        assert len(law)==a**(n-1) and set(law.values())=={stay/a**(n-1)}
    print("cover orders checked",3)

if __name__=='__main__':
    retained(4,4)
    for a in (1,2,4):
        check(4,a)
    a,n,k=512,256,1400000
    rho=F(a*a-1,a*a+1)
    err=n*power_upper(rho,k)
    prob=F(a,a+1)**(n-1)
    stay=F(a,a+1)**2*F(a*a,a*a+1)**(n-2)
    assert err<F(59,10000) and prob-err>F(602,1000)
    assert stay>F(995,1000)
    print("stationary, error upper, lower bound, stay",*map(float,(prob,err,prob-err,stay)))
