"""Enumerate private choices, the resulting pool size and shared exposure."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from verify_transfer_upkeep import H, rates


def availability(labels):
    # The family cannot see success until after the purchase.
    n = max(labels)+1
    return sum(H**sum(w)*(1-H)**(n-sum(w)) for w in product((0,1),repeat=n)
               if any(w[i] for i in labels))


def check():
    first,second = (0,0),(0,1)
    for draw,cut in ((first,Q(1,5)),(second,Q(1,21))):
        for cost in (Q(1,50),Q(1,21),Q(1,8),Q(1,5),Q(1,4)):
            for rate in rates:
                old = rate*availability(draw)/H
                new = rate*(1-cost)*availability(draw+(max(draw)+1,))/H
                assert (new>old)==(cost<cut)
                assert (new==old)==(cost==cut)
    assert min(rates)*availability(second)/H>Q(21,20)
    dist = {1:Q(1)}
    for n in range(1,101):
        mean = sum(k*w for k,w in dist.items())
        assert sum(dist.values())==1
        assert sum(k*k*w for k,w in dist.items())==2*(n-1)+mean
        if n in (4,10,25,50,100):
            print(n,float(mean),float(mean/n))
        nxt = defaultdict(Q)
        for k,w in dist.items():
            nxt[k+1] += w/k
            nxt[k] += w*(k-1)/k
        dist = nxt
    for k in range(1,51):
        probes = list(product(range(k),repeat=2))
        assert sum(x==y for x,y in probes)==k
        old = availability(first)+(k-1)*availability(second)
        new = Q(7,8)*(availability(first+(1,))+(k-1)*availability(second+(2,)))
        assert (new>old)==(k==1)
        for hit in range(1,min(2,k)+1):
            overlap = sum(x<hit or y<hit for x,y in probes)
            assert overlap==k*k-(k-hit)**2<=4*k


if __name__ == "__main__":
    check()
