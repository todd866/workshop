"""Enumerate local phase comparisons, two ticks and independent retention."""
from collections import Counter
from fractions import Fraction as F


def arrivals(n, offset):
    return [sum((((x >> i) ^ (x >> ((i+1) % n)) ^ (offset >> i)) & 1) << i
                for i in range(4)) for x in range(1 << n)]


groups = [arrivals(4, 0), arrivals(4, 1)]
for offset in range(16):
    assert Counter(arrivals(4, offset)) == Counter(groups[offset.bit_count() % 2])
    assert Counter(arrivals(5, offset)) == Counter({x: 2 for x in range(16)})  # cut the ring


def distribution(group, h):
    a, b = h.numerator, h.denominator
    counts = Counter()
    for keep in range(16):
        k = keep.bit_count()
        weight = a**k * (b-a)**(4-k)
        for past in group:
            for now in group:
                counts[now | (past & keep)] += weight
    assert sum(counts.values()) == 256*b**4
    return {x: F(w, 256*b**4) for x, w in counts.items()}


def project(law, mask):
    result = Counter()
    for x, prob in law.items():
        result[x & mask] += prob
    return result


reader = F(375, 14276)
for h in sorted({F(i, 100) for i in range(101)} | {F(1, 3)}):
    even, odd = [distribution(g, h) for g in groups]
    for mask in range(15):
        assert project(even, mask) == project(odd, mask)
    returns = []
    for law in (even, odd):
        value = sum(6*p/(1+x.bit_count()) for x, p in law.items())
        a = (1-h/2)/2
        assert value == F(6, 5)*(1+a+a**2+a**3+law.get(0, 0))
        returns.append((6+value)/2-4)
    assert even[0] == (1+6*(1-h)**2+(1-h)**4)/64 and odd.get(0, 0) == 0
    assert returns[0]-returns[1] == F(3, 5)*even[0]
    if F(3, 10) <= h <= F(1, 3):
        assert returns[1] < reader < returns[0]
    if h in (0, F(3, 10), F(1, 3), 1):
        print(h, 'even, odd, timing:', *returns, reader)
