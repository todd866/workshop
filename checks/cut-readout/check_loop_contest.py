"""Enumerate every nonempty team of distinct triangles on six labels."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import factorial


def score(k, h, c):
    return max(0, k*(k+1)-c*h)*Q(factorial(k), k**k)


def main():
    edges = list(combinations(range(6), 2))
    faces = [sum(1 << edges.index(e) for e in combinations(t, 2))
             for t in combinations(range(6), 3)]
    readings = [sum((((z >> a) ^ (z >> b)) & 1) << j
                    for j, (a, b) in enumerate(edges)) for z in range(64)]
    # Direct entropy from all source assignments, without using a graph formula.
    ranks = {}
    rows = Counter()
    supports = {3: Counter(), 4: Counter()}

    def visit(i, k, mask):
        if i < len(faces):
            visit(i+1, k, mask)
            visit(i+1, k+1, mask | faces[i])
            return
        if not k:
            return
        if mask not in ranks:
            hist = Counter(z & mask for z in readings)
            n = len(hist)
            assert n & (n-1) == 0 and set(hist.values()) == {64//n}
            ranks[mask] = n.bit_length()-1
        h = ranks[mask]
        rows[k, h] += 1
        if k in supports and h == 3:
            supports[k][mask] += 1

    visit(0, 0, 0)
    assert sum(rows.values()) == 2**20-1
    assert len(supports[4]) == 15 and supports[3] == Counter({m: 4 for m in supports[4]})
    for mask in supports[4]:
        verts = {v for i, e in enumerate(edges) if mask >> i & 1 for v in e}
        assert len(verts) == 4 and mask.bit_count() == 6 and supports[4][mask] == 1
    print(sum(rows.values()), "teams,", len(ranks), "distinct edge sets")
    for c, total in ((Q(4, 5), 60), (Q(76, 37), 75), (Q(12, 5), 15)):
        scores = {s: score(*s, c) for s in rows}
        top = max(scores.values())
        winners = {s: rows[s] for s in rows if scores[s] == top}
        assert sum(winners.values()) == total
        print(c, top, winners)
    # Separate reset of every loop, two bits per loop.
    c = Q(12, 5)
    assert score(1, 2, c) == score(2, 3, c) == 0
    assert score(3, 3, c) == Q(16, 15) and score(4, 3, c) == Q(6, 5)
    assert max(score(k, 2*k, c) for k in range(1, 21)) < 1
    for k in (3, 4):
        for u in range(3):
            for v in range(17):
                dest = {(u, v)}
                for i in range(k):
                    dest.add(((u+1) % 3, (4*v+i) % 17))
                    for j in range(k):
                        dest.add(((u+2) % 3, (16*v+4*i+j) % 17))
                assert len(dest) == 1+k+k*k


if __name__ == "__main__":
    main()
