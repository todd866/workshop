"""Construct and verify a 116-pattern repair law by symmetric circulant blocks."""
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter


def seed(mask):
    return [1]+[1-2*((mask >> (min(i,29-i)-1)) & 1) for i in range(1,29)]


# Search witnesses. Check every entry without relying on the search.
blocks = [seed(m) for m in (755,1723,12454,2833)]
for lag in range(1,29):
    assert sum(s[i]*s[(i+lag)%29] for s in blocks for i in range(29)) == 0
layout = ((1,2,3,4),(-2,1,-4,3),(-3,4,1,-2),(-4,-3,2,1))
rows = []
for group in layout:
    for i in range(29):
        rows.append([(1 if k>0 else -1)*blocks[abs(k)-1][(j-i)%29]
                     for k in group for j in range(29)])
patterns = [tuple(x*row[0]*y*rows[0][0] for x,y in zip(row[1:],rows[0][1:]))
            for row in rows]
assert len(set(patterns)) == 116 and all(len(row)==115 for row in patterns)
assert Counter(map(sum,patterns)) == {115:1,-1:115}
assert all(sum(x != y for x,y in zip(a,b)) == 58 for a,b in combinations(patterns,2))
cols = list(zip(*patterns))
assert all(sum(col)==0 for col in cols)
for a,b in combinations(cols,2):
    assert sorted(Counter(zip(a,b)).values()) == [29]*4
packed = [sum((x<0)<<i for i,x in enumerate(col)) for col in cols]
triples = Counter(116-2*(a^b^c).bit_count() for a,b,c in combinations(packed,3))
assert 113*sum(k*v for k,v in triples.items()) == 116*sum(triples.values())
for i,j in combinations(range(115),2):
    ij = packed[i]^packed[j]
    assert sum((116-2*(ij^x).bit_count())**2 for x in packed) == 116**2
assert 113*sum(k*k*v for k,v in triples.items()) == 116**2*sum(triples.values())
print("triple sums",sorted(triples.items()))
mean = sum(Q((2**k)%116,2**k) for k in range(128))
assert Q(116,2**127) < Q(1,10**30)
print("mean bits",float(mean),"first 99.9%",next(k for k in range(128)
      if 1000*((2**k)%116) <= 2**k))
print("116 rows, 6555 pairs, 6670 distances,",sum(triples.values()),"triples passed")
