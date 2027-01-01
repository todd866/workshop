"""RayMesh. Python 3.10+, integer and rational checks."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, prod

A = 1+8+128+256
B = 1+16+64+128
H = [4291, 5081, 5889, 6689, 7458, 8177, 8833, 9420, 9933]
LINES = [sum(1 << (3*r+c) for c in range(3)) for r in range(3)]
LINES += [sum(1 << (3*r+c) for r in range(3)) for c in range(3)]


def mask(bits):
    value = 0
    for i in range(6):
        if bits >> i & 1:
            value ^= LINES[i]
    return value


def corners(x):
    return tuple(sum(x >> (3*r+c) & 1 for r in rr for c in cc) % 2
                 for rr in combinations(range(3), 2) for cc in combinations(range(3), 2))


def geometry():
    assert A.bit_count() == B.bit_count() == 4
    assert not any(corners(A)) and any(corners(B))
    images = [mask(bits) for bits in range(64)]
    assert Counter(Counter(images).values()) == {2: 32}
    summary = Counter()
    for x in range(512):
        reachable = {x ^ z for z in images}
        assert (0 in reachable) == (511 in reachable) == (not any(corners(x)))
        assert all(corners(x) == corners(y) for y in reachable)
        if x.bit_count() == 4:
            summary[min(y.bit_count() for y in reachable)] += 1
    assert summary == {0: 9, 1: 81, 2: 36}
    for order in permutations(range(6)):
        for b in range(64):
            x = A
            for i in order:
                if b >> i & 1:
                    x ^= LINES[i]
            assert x == A ^ images[b]
    for x, counts in [(A, [2,0,0,12,18,18,12,0,0,2]), (B, [0,0,6,14,12,12,14,6,0,0])]:
        hist = Counter((x ^ z).bit_count() for z in images)
        assert [hist[i] for i in range(10)] == counts
    for n in range(1, 4):
        for ix in combinations(range(9), n):
            restricted = sum(1 << i for i in ix)
            hist = Counter(z & restricted for z in images)
            assert len(hist) == 2**n and set(hist.values()) == {2**(6-n)}
            # A fixed half-turn shift identifies whole projected histories.
            shift = next(b for b in range(64) if not (images[b] ^ A ^ B) & restricted)
            assert all((images[b] ^ A) & restricted ==
                       (images[b ^ shift] ^ B) & restricted for b in range(64))
    print("512 boards, 720 orders, 129 restrictions. Weight-four classes", dict(summary))


def schedule():
    # Every nonzero difference changes a sign for all offsets in one coordinate.
    for d in range(1, 64):
        i = (d & -d).bit_length()-1
        assert all(((x+d) >> i & 1) != (x >> i & 1) for x in range(2 << i))
    for off in [(0,)*6, (1, 2, 4, 8, 16, 32), (0, 3, 2, 1, 31, 13)]:
        steps = [sum(((t+x) >> i & 1) << i for i, x in enumerate(off)) for t in range(64)]
        assert sorted(steps) == list(range(64))
        assert sum((A ^ mask(b)) in (0, 511) for b in steps) == 4
        assert not any((B ^ mask(b)) in (0, 511) for b in steps)
    assert all(mask(b) == mask(63-b) for b in range(64))
    # A polynomial positive on one chosen half-box has a larger torus mean
    # than its maximum outside for this exponent. Divide by 2^(6*n).
    n = 32
    assert Q(comb(2*n, n), 4**n)**6 > Q(1, 2**n)
    print("All 63 offsets separated. Alternating all signs preserves every mask.")


def survival():
    u = [prod(Q(H[k]*(9-k), 9000*(10000-H[k])) for k in range(i, 9))
         for i in range(10)]
    bound = [u[i]+u[9-i] for i in range(10)]
    low = Q(4, 1000)
    upper = sum(bound[(B ^ mask(b)).bit_count()] for b in range(64))/64
    assert low/16 > 22*upper
    assert low > 67*max(bound[2:8])
    assert low*Q(999, 1000)**64 > 60*max(bound[2:8])
    print("One contact with independent initial phases", float(low/16), float(upper))
    print("64 trials with attrition", float(low*Q(999, 1000)**64), float(max(bound[2:8])))


if __name__ == "__main__":
    geometry()
    schedule()
    survival()
