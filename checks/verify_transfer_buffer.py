"""Pairwise-identical sources, independent gate errors, one capped account."""
from collections import Counter
from itertools import product
from fractions import Fraction as Q


def kernel(j,e):
    # Each even word has weight j/8, each odd word (2-j)/8.
    words = list(product(range(2),repeat=3))
    source = {w:j if sum(w)%2==0 else 2-j for w in words}
    for i in range(3):
        pairs = Counter()
        for w,m in source.items():
            pairs[w[:i]+w[i+1:]] += m
        assert set(pairs.values())=={2}
    changes = Counter()
    for w,m in source.items():
        for flips in words:
            count = sum(flips)
            net = sum((2*s-1)*(s^f) for s,f in zip(w,flips))
            changes[12*net-3] += m*e**count*(100-e)**(3-count)
    scale = 8*100**3
    assert sum(changes.values())==scale
    assert sum(k*v for k,v in changes.items())*100==(1500-36*e)*scale
    return {k:v for k,v in changes.items() if v},scale


def survive(j,e,cap,n):
    changes,scale = kernel(j,e)
    states = {cap:1}
    for _ in range(n):
        new = Counter()
        for b,w in states.items():
            for k,v in changes.items():
                if b+k>=3:
                    new[min(cap,b+k)] += w*v
        states = new
    return Q(sum(states.values()),scale**n)


def check():
    for i in range(51):
        e = Q(i,100)
        odd,mid,even = (survive(j,i,3,1) for j in range(3))
        assert odd-even == (1-e)*(10*e**2-8*e+1)/4
        assert odd+even==2*mid
        assert (odd>even)==(i<=15)
    for e in (0,1,10,25):
        for cap in (3,12,24,48):
            row = [survive(j,e,cap,100) for j in range(3)]
            if not e:
                assert row[0]==1>row[1]>row[2]
                if cap==3:
                    assert row==[Q(1),Q(7,8)**100,Q(3,4)**100]
            else:
                assert max(row)<1
            if e==25:
                assert (row[0]>row[2])==(cap>3)
            print(e,cap,*(f"{float(s):.7g}" for s in row))


if __name__ == "__main__":
    check()
