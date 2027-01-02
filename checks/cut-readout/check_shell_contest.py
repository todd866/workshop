"""Exact upper-level comparison over all nonempty sets of shells on six labels."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import factorial


def rank(columns):
    basis = {}
    for col in columns:
        while col:
            i = col.bit_length()-1
            if i not in basis:
                basis[i] = col
                break
            col ^= basis[i]
    return len(basis)


def score(k, bits, c):
    return max(0, k*(k+1)-bits*c)*Q(factorial(k), k**k)


def main():
    sites = range(6)
    edges = list(combinations(sites, 2))
    triangles = list(combinations(sites, 3))
    shells = list(combinations(sites, 4))
    incidence = [sum(1 << edges.index(e) for e in combinations(t, 2)) for t in triangles]
    faces = [sum(1 << triangles.index(t) for t in combinations(s, 3)) for s in shells]
    readings = [sum(1 << j for j, (a, b) in enumerate(edges)
                    if (z >> a ^ z >> b) & 1) for z in range(64)]
    hist = Counter()
    for mask in range(1, 1 << len(shells)):
        cols = [col for i, col in enumerate(faces) if mask >> i & 1]
        k = len(cols)
        triangles_used = edges_used = 0
        for col in cols:
            triangles_used |= col
        boundary = [col for j, col in enumerate(incidence) if triangles_used >> j & 1]
        for col in boundary:
            edges_used |= col
        counts = Counter(r & edges_used for r in readings)
        n = len(counts)
        assert n & (n-1) == 0 and set(counts.values()) == {64//n}
        h = n.bit_length()-1
        # b2 for the original face union, b3 only after adjoining formal 3-cells.
        b2 = len(boundary)-rank(boundary)
        b3 = k-rank(cols)
        hist[k, h, len(boundary), b2, b3] += 1
    assert sum(hist.values()) == 32767
    for c, expected in ((Q(2), 30), (Q(12, 5), 30), (Q(1205, 369), 36), (Q(10, 3), 6)):
        vals = {s: score(*s[:2], c) for s in hist}
        best = max(vals.values())
        winners = {s: hist[s] for s in hist if vals[s] == best}
        assert sum(winners.values()) == expected
        assert all(s in ((4, 4, 10, 4, 0), (5, 4, 10, 4, 1)) for s in winners)
        print(c, best, winners)
    for k in (4, 5):
        for u in range(3):
            for v in range(26):
                dest = {(u, v)}
                for i in range(k):
                    y = (5*v+i) % 26
                    assert 21*(y-i) % 26 == v
                    dest.add(((u+1) % 3, y))
                    for j in range(k):
                        dest.add(((u+2) % 3, (5*y+j) % 26))
                assert len(dest) == 1+k+k*k
    print("32767 teams, 156 full harvests")


if __name__ == "__main__":
    main()
