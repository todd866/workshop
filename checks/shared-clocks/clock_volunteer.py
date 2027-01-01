"""Enumerate the actual ordered writes independently of the reachability formula."""
from collections import Counter
from fractions import Fraction as F
from itertools import product

words=list(product(range(3),repeat=5))
seeds=[w for w in product(range(2),repeat=5) if sum(w)==2]
targets=[5-k.bit_count() for k in range(1,31)]

def replay(seed, roles):
    x=list(seed)
    seen={sum(x)}
    for b in (1,0):
        for i,mode in enumerate(roles):
            if mode==2 or (mode==1 and seed[i]!=b):
                x[i]=b
                seen.add(sum(x))
    return seen

def verify():
    hits=Counter()
    for seed in seeds:
        reachable={w:replay(seed,w) for w in words}
        for w,seen in reachable.items():
            u=sum(a==0 and m>0 for a,m in zip(seed,w))
            v=sum(a==1 and m>0 or a==0 and m==2 for a,m in zip(seed,w))
            assert seen==set(range(min(2,2+u-v),3+u))
            hits[w]+=sum(t in seen for t in targets)
            for i in range(5):
                full=w[:i]+(2,)+w[i+1:]
                assert seen<=reachable[full]
    for w in words:
        if 1 not in w:
            m=w.count(2)
            assert F(hits[w],300)==F(5+4*m-m*(m-1)//2,15)
        if 0 not in w:
            m=w.count(2)
            assert F(hits[w],300)==F(5,6)+F([0,0,3,7,10,10][m],60)
    for resident in (0,1):
        for i,j in product(range(21),repeat=2):
            p,r=F(i,20),F(j,20)
            gap=r*F(hits[(2,)*5]-hits[(resident,)*5],300)
            for mates in product((resident,2),repeat=4):
                k=mates.count(2)
                gap+=(1-r)*p**k*(1-p)**(4-k)*F(hits[(2,)+mates]-hits[(resident,)+mates],300)
            expected=(r*F(2,3)+(1-r)*4*(1-p)/15 if resident==0
                      else r/6+(1-r)*p*(1-p)/5)
            assert gap==expected
    assert 2*F(332,5*600000)<F(1,3600)
    print('72900 assembly cases, 12150 focal comparisons, 882 frequency checks passed')

if __name__=='__main__':
    verify()
