"""Exact reduced purities of independent diagonal two-counter shells."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations
from math import prod


def profile(q, blocks, extra):
    sizes = [sum(q[i] for i in group) for group in blocks]
    D = [s+2+2*x for s,x in zip(sizes,extra,strict=True)]
    tag = {i:k for k,g in enumerate(blocks) for i in g}
    laws = {}
    for s in product((0,1),repeat=len(q)):
        laws[s] = prod(sizes[k]+extra[k]+1-sum(s[i]*q[i] for i in g)
                       for k,g in enumerate(blocks))
    Z = sum(laws.values())

    def purity(indices):
        counts = Counter()
        for s,w in laws.items():
            counts[tuple(s[i] for i in indices)] += w
        return F(sum(w*w for w in counts.values()), Z*Z)

    p = [purity([i]) for i in range(len(q))]
    b = [F(v,D[tag[i]]) for i,v in enumerate(q)]
    assert all(2*r-1 == t*t for r,t in zip(p,b))
    diff = {}
    for i,j in combinations(range(len(q)),2):
        d = p[i]*p[j]-purity([i,j])
        assert (d>0) == (tag[i]==tag[j])
        assert d == ((b[i]*b[j])**2/4 if tag[i]==tag[j] else 0)
        diff[i,j] = d
    return p,diff


def partitions(n):
    if not n:
        yield []
        return
    for blocks in partitions(n-1):
        yield blocks+[[n-1]]
        for i in range(len(blocks)):
            yield blocks[:i]+[blocks[i]+[n-1]]+blocks[i+1:]


if __name__ == "__main__":
    # Capacities 14 vs (8,9,8).
    curved = profile([2,4,8],[[0,1,2]],[0])
    flat = profile([2,4,6],[[0],[1],[2]],[6,5,2])
    assert curved[0] == flat[0] and curved[1] != flat[1]
    print(curved,flat)
    count = 0
    for n in range(1,7):
        for blocks in partitions(n):
            for q in ([1]*n,list(range(1,n+1)),[2**i for i in range(n)]):
                profile(q,blocks,list(range(len(blocks))))
                count += 1
    print(count, "partition and charge cases passed")
