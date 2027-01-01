"""Exact sign cell volumes and direct board evaluation. Python 3.10+."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial


def density(t):
    # Derivative of the volume of a four-cube cut by sum <= t.
    return sum((-1)**j * comb(4, j) * max(Q(0), t-j)**3 for j in range(5))/factorial(3)


def law(u):
    # Half-circle bits b and interior variables y give phases (b+y)/2.
    # Reflect the second and fourth interior variable for the two minus signs.
    out = {}
    for bits in product(range(2), repeat=4):
        a, b, c, d = bits
        offset = 2*u - (a-b+c-d) + 2
        out[bits] = sum(density(offset+2*j) for j in range(-5, 6))/8
    assert all(isinstance(v, Q) and v > 0 for v in out.values())
    assert sum(out.values()) == 1
    for group in combinations(range(4), 3):
        for triple in product(range(2), repeat=3):
            assert sum(w for x, w in out.items() if tuple(x[i] for i in group) == triple) == Q(1, 8)
    return out


def pays(row, adjacent):
    r = (row[0], row[1], adjacent[0])
    c = (row[2], row[3], adjacent[2])
    # Accessible layout after the fixed shifts. Pick an interior load.
    k = sum(x ^ y for x in r for y in c)
    return 775 - 7 * min(k, 9-k) >= 772


def scan(weights):
    hist = [Q(0)]*4
    for a, b, c in product(weights, repeat=3):
        n = pays(a, b) + pays(b, c) + pays(c, a)
        hist[n] += weights[a]*weights[b]*weights[c]
    assert sum(hist) == 1
    return 1-hist[0], sum(i*x for i, x in enumerate(hist))/3


def main():
    plus, neutral, minus = [law(u) for u in (Q(0), Q(1, 4), Q(1, 2))]
    assert all(neutral[x] == (plus[x]+minus[x])/2 == Q(1, 16) for x in plus)
    a, b, c = map(scan, (plus, neutral, minus))
    assert a == (Q(25, 108), Q(1, 12))
    assert b == (Q(181, 1024), Q(1, 16))
    assert c == (Q(415, 3456), Q(1, 24))
    print("Three boards, 4096 joint records per law. Union and single-board probabilities:", a, b, c)
    high, base, low = a[0], b[0], c[0]
    mean = (high+low)/2
    both = (high**2+low**2)/2
    assert base-mean == Q(1, 1024)
    assert (base-low)/(high-low) == Q(1567, 3080)
    assert high/(high+low) == Q(160, 243)
    assert both > base**2 > mean**2
    critical = (base-mean)/(base-mean+both-base**2)
    print("Two contacts:", both, base**2, "fresh fraction threshold:", critical)
    for fresh in (0, Q(1, 4), critical, Q(1, 2), 1):
        lead = (1-fresh)*(mean-base) + fresh*(both-base**2)
        assert (lead > 0) == (fresh > critical)
        assert (lead == 0) == (fresh == critical)


if __name__ == "__main__":
    main()
