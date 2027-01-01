"""Optimise stationary memory at every table for a switching pair of laws."""
from math import isqrt
from fractions import Fraction as Q
from verify_shared_reader import P,T,den,all_masks

scale = 10**30


def optimum(p,q,h):
    if p == q:
        return Q(0),Q(0),1
    a = (1-2*h)*(1-p)*(1-q)
    c = p*q+h*(p*(1-q)+q*(1-p))
    assert c > 0 and a >= 0
    if a <= c:
        return abs(q-p),abs(q-p),1
    root = Q(isqrt(a*c*scale**2//1),scale)
    lower = 1-a-c+2*root
    assert lower>0
    return abs(q-p)/(lower+Q(2,scale)),abs(q-p)/lower,Q(isqrt(a*10**6//c),1000)


def compare(h,expected):
    groups = {}
    for mask,(p,q) in enumerate(zip(all_masks(P),all_masks(T),strict=True)):
        groups.setdefault(tuple(sorted((p,q))),[]).append(mask)
    scores = [(optimum(Q(p,den),Q(q,den),h),masks) for (p,q),masks in groups.items()]
    scores.sort(reverse=True)
    (lo,hi,L),best = scores[0]
    ties = [m for s,m in scores if s[1]>=lo]
    if len(ties)>1:
        assert all(s==(lo,lo,1) for s,m in scores if s[1]>=lo)
    assert set(sum(ties,[])) == expected
    assert len(groups)==1500 and sum(map(len,groups.values()))==65536
    print(h,sorted(expected),"L (floor to 0.001)",float(L),
          "contrast",float(lo),"score gain",float(hi**2/4))


if __name__ == '__main__':
    def table(counts):
        return sum(1<<i for i,w in enumerate(sorted(P)) if sum(w) in counts)

    for h in (Q(0),Q(1,10**6)):
        compare(h,{table({4})})
    for h in (Q(1,10**5),Q(1,10000),Q(1,1000)):
        compare(h,{table({3})})
    for h in (Q(1,100),Q(1,4)):
        compare(h,{table({2,4})})
    for h in (Q(49,100),Q(499,1000),Q(1,2)):
        compare(h,{table({0,2,4}),table({1,3})})
