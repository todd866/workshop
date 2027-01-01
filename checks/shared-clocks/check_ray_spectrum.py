"""Exact finite tests for CLOCK_RAY_SPECTRUM.md. Python 3.10+, stdlib."""
from collections import Counter
from heapq import heapify, heappop, heappush
from itertools import combinations, product
from fractions import Fraction

sites = range(16)
edges = list(combinations(sites, 2))
size = 1 << 16
winner = 0b1111010011000010
other = 0b0000011010110111


def digits(k):
    return tuple((k >> i) & 1 for i in sites)


def words(k):
    a = k | (k << 16)
    return tuple((a >> j) & 15 for j in sites)


def speeds(k):
    # Independent implementation of the ideal four-arm loading law.
    b = digits(k)
    return tuple(sum(c*(2*b[(i+j) % 16]-1)
                     for j, c in enumerate((1, 2, 4, 8))) for i in sites)


def shifts(k):
    b = digits(k)
    for j in sites:
        r = b[j:]+b[:j]
        yield r
        yield tuple(1-v for v in r)


def marginals(k, mask):
    return Counter(tuple(b[i] for i in mask) for b in shifts(k))


def checks():
    for n in range(1, 4):
        for mask in combinations(sites, n):
            assert marginals(winner, mask) == marginals(other, mask)
    for k, sign in ((winner, -1), (other, 1)):
        assert set(marginals(k, (0, 1, 2, 3)).values()) == {2}
        m = marginals(k, (0, 1, 2, 4))
        assert sum((-1)**sum(mask)*n for mask, n in m.items()) == 8*sign
    for i, j in edges:
        def mean_gap_sum(k):
            return sum((v[i]-v[j])**2 for v in
                       (speeds(sum(a << t for t, a in enumerate(b))) for b in shifts(k)))
        assert mean_gap_sum(winner) == mean_gap_sum(other)
    for k, losses in ((winner, 0), (other, 4)):
        for b in shifts(k):
            v = speeds(sum(a << i for i, a in enumerate(b)))
            assert sum(v) == 0 and sum(x*x for x in v) == 1360
            assert sum((v[i]-v[j])**2 for i, j in edges) == 16*1360
            assert sum(v[i] == v[j] for i, j in edges) == losses
    # Exact extrema for a box of errors, including equal window labels.
    for i, j, e, f in product(sites, sites, (-15, 15), (-15, 15)):
        gap = 64*(i-j)+e-f
        assert (270336*gap**2 >= 4*67584*32**2) == (i != j)
    print("696 nonempty subsets of up to three bits agree, each shaft uniform, nonconsecutive four-bit parity differs")


def access(cost, roots, strict):
    seen = set(roots)
    todo = list(roots)
    for k in todo:
        for i in sites:
            j = k ^ (1 << i)
            if j not in seen and cost[j] >= cost[k]+strict:
                todo.append(j)
                seen.add(j)
    return len(seen)


def barriers(cost, roots):
    # Minimum possible maximum cost on a single-bit path to any winner.
    q = [(0, k) for k in roots]
    heapify(q)
    best = [121]*size
    while q:
        val, k = heappop(q)
        if best[k] <= val:
            continue
        best[k] = val
        for i in sites:
            j = k ^ (1 << i)
            level = max(val, cost[j])
            if level < best[j]:
                heappush(q, (level, j))
    return Counter(v-c for v, c in zip(best, cost, strict=True))


def spectrum():
    cost = []
    for k in range(size):
        w = words(k)
        v = speeds(k)
        lost = sum(n*(n-1)//2 for n in Counter(w).values())
        assert all(x == 2*i-15 for x, i in zip(v, w, strict=True))
        assert sum((v[i]-v[j])**2 < 1 for i, j in edges) == lost
        cost.append(lost)
    roots = [k for k, c in enumerate(cost) if not c]
    assert len(roots) == 256 and cost[winner] == 0 and cost[other] == 4
    rotations = set()
    for k in roots:
        b = digits(k)
        rotations.add(min(b[i:]+b[:i] for i in sites))
    assert len(rotations) == 16
    assert Fraction(sum(cost), 120*size) == Fraction(1, 16)
    assert access(cost, roots, 1) == 57664
    assert access(cost, roots, 0) == 64128
    heights = barriers(cost, roots)
    assert heights == {0: 64288, 1: 992, 2: 256}
    print("65536 rings, 7864320 pairs, 256 winners, 16 up to rotation")
    print("Strictly improving paths: 57664. Allowing neutral steps: 64128.")
    print("Minimax extra failed pairs:", dict(sorted(heights.items())))


if __name__ == "__main__":
    checks()
    spectrum()
