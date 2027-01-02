"""Exact finite controls for the four-phase, energy-filtered tree."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod

tags = range(4)
weight = (2, 1, 0, 1)  # in eighths for each attempted edge
bits = ((1, 1), (1, -1), (-1, -1), (-1, 1))


def edge(s, t):
    return F(1, 2) if t == 4 else F(weight[(t-s) % 4], 8)


for s in tags:
    assert sum(edge(s, t) for t in range(5)) == 1
    seen = Counter()
    for e, b in product(tags, repeat=2):
        child, spent = (s+e) % 4, (e+s-b) % 4
        assert ((child-s) % 4, (child-spent) % 4) == (e, b)
        seen[child, spent] += 1
    assert len(seen) == 16
    for j in range(2):
        assert sum(edge(s, t)*bits[t][j] for t in tags) == F(bits[s][j], 4)
    assert sum(edge(s, t)*2*weight[(t-s) % 4] for t in tags) == F(3, 2)
    for t in tags:
        assert sum(seen[t, h] for h in tags)*F(weight[(t-s) % 4], 32) == edge(s, t)

# Test the reverse channel and even-power bound for all empirical laws of size 12.
laws = 0
for counts in product(range(13), repeat=4):
    if sum(counts) != 12:
        continue
    laws += 1
    x, y = (sum(F(counts[i]*bits[i][j], 12) for i in tags) for j in range(2))
    for s in tags:
        assert sum(2*edge(s, t)*counts[t]/12 for t in tags) == (
            1+(x*bits[s][0]+y*bits[s][1])/2)/4
    for n in range(1, 13):
        assert 2*(((x+y)/2)**(2*n)+((x-y)/2)**(2*n)) <= x**(2*n)+y**(2*n)

# Count ordered sibling observations by their histogram, including failed edges.
hist = Counter({(0,)*5: 1})
for b in range(1, 11):
    nxt = Counter()
    for row, count in hist.items():
        for i in range(5):
            nxt[row[:i]+(row[i]+1,)+row[i+1:]] += count
    hist = nxt
    mass = mean = second = 0
    for row, count in hist.items():
        prob = count*prod(edge(0, i)**k for i, k in enumerate(row))
        z = F(4*(row[0]+row[1]-row[2]-row[3]), b)
        mass += prob
        mean += prob*z
        second += prob*z*z
    assert mass == mean == 1 and second == F(b+7, b)
    m = F(1)
    for depth in range(1, 65):
        m = (8*m+b-1)/b
        if b > 8:
            assert m <= F(b-1, b-8)
        if b == 8:
            assert m == 1+F(7*depth, 8)
print(laws, "empirical laws,", sum(hist.values()), "ordered outcomes at ten ports")
