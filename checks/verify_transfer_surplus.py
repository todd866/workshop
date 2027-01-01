"""Exact first-passage counts from all eight supply words at matched pair laws."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product


def income(a, cap):
    counts = Counter()
    pairs = [Counter() for _ in range(3)]
    for bits in product(range(2), repeat=3):
        w = a if sum(bits) % 2 == 0 else 8-a
        for marginal, pair in zip(pairs, combinations(bits, 2)):
            marginal[pair] += w
        donors = list(i for i, b in enumerate(bits) if b)
        for b in bits:
            if not b and donors:
                donors.pop()
        counts[min(len(donors), cap)] += w
    assert all(set(c.values()) == {8} and len(c) == 4 for c in pairs)
    assert sum(j*w for j,w in counts.items()) == (24 if cap == 3 else 8+2*a)
    return {j:w for j,w in counts.items() if w}


def first_passage(a, cap, num, den, rounds):
    alive = {0:1}
    scale = 1
    out = []
    flows = income(a, cap)
    for t in range(1, rounds+1):
        scale *= den
        new = Counter()
        for x, n in alive.items():
            for u, w in flows.items():
                y = num*x+u*scale
                if y < 3*scale:
                    new[y] += n*w
        alive = new
        out.append(1-Q(sum(alive.values()), 32**t))
    return out


for cap, num in product((1,3), (2,3)):
    den = num+1
    results = [first_passage(a, cap, num, den, 12) for a in range(9)]
    if num == 2:
        for a, values in enumerate(results):
            p = Q(8-a,32) if cap == 3 else 0
            assert values == [1-(1-p)**t for t in range(1,13)]
    if cap == 1 and num == 3:
        for a, values in enumerate(results):
            assert values[:4] == [0]*4 and values[4] == Q(8+2*a,32)**5
        assert all(x[-1] < y[-1] for x,y in zip(results,results[1:]))
    print("cap", cap, "retention", Q(num,den), "odd/even by 12",
          *(str(row[-1]) for row in (results[0], results[-1])))
for n in range(1,101):
    assert (Q(3,4)*n*Q(65,7233) > Q(1,4)) == (n >= 38)
print("36 supply regimes and 100 renewal thresholds checked")
