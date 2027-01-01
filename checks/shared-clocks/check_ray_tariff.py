"""Finite checks for CLOCK_RAY_TARIFF.md. Python 3.10+, standard library."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb

def signs(w):
    return [2*((w >> i) & 1)-1 for i in range(16)]


def shifts(b):
    return [b[i:]+b[:i] for i in range(16)]


def decode(mask, data):
    offsets = [i for i in range(16) if mask >> i & 1]
    k = len(offsets)
    if not k:
        return []
    width = (16-k)//k
    return [(i, (-1 if data >> r & 1 else 1) *
             (1+((data >> (k+r*width)) & ((1 << width)-1))))
            for r, i in enumerate(offsets)]


def rows(b, taps):
    return [[r[i]*a for i, a in taps] for r in shifts(b)]


def extremes(row):
    # Each drive is attenuated independently by 31/32 or 1.
    base = sum(row)
    return (32*base-sum(max(a, 0) for a in row),
            32*base-sum(min(a, 0) for a in row))


def check_ring(mask, data, word):
    taps = decode(mask, data)
    mat = rows(signs(word), taps)
    assert sum(abs(a) for _, a in taps) == 15
    assert sorted(map(sum, mat)) == list(range(-15, 16, 2))
    bounds = sorted(map(extremes, mat))
    # At S=10 the rate is 2/3 of the raw integer, so 48 units give gap one.
    assert all(b[0]-a[1] == 48 for a, b in zip(bounds, bounds[1:]))
    for row in mat:
        ends = [sum((31 if a > 0 else 32)*a for a in row),
                sum((32 if a > 0 else 31)*a for a in row)]
        assert tuple(ends) == extremes(row)
    # Angle of each block sum advances by 2vT. At T=3pi/4,
    # this is an odd multiple of pi. Compare all relative phases.
    units = [Q(2, 3)*sum(row)*2*Q(3, 4) for row in mat]
    assert all((x-y) % 2 == 0 for x, y in combinations(units, 2))
    print("mask, data, word", hex(mask), hex(data), hex(word), "taps", taps)


def four():
    # Exact integer gain search over the four-input decoder.
    passing = []
    for g in combinations_with_replacement(range(1, 9), 4):
        y = sorted(sum(s*a for s, a in zip(sig, g))
                   for sig in product((-1, 1), repeat=4))
        gap = min(b-a for a, b in zip(y, y[1:]))
        if gap == 0:
            continue
        scale = sum(g)
        # S^2 = 101. Check (63 gap - 2 scale) S >= 64 scale.
        num = 63*gap-2*scale
        if num > 0 and num*num*101 >= (64*scale)**2:
            passing.append(g)
    assert passing == [(1, 2, 4, 8)]
    data = (1 << 7) | (3 << 10) | (7 << 13)
    check_ring(15, data, 0b1111010011000010)
    print("four gains", comb(11, 4), "sorted choices,", passing)


def four_masks():
    # One bit per possible inherited 16-bit word, in numeric order.
    all_rings = (1 << 65536)-1
    cols = [all_rings // ((1 << (1 << i))+1) << (1 << i) for i in range(16)]
    cache = {}
    total = working = 0
    for offsets in combinations(range(16), 4):
        key = min(tuple(sorted((j-i) % 16 for j in offsets)) for i in offsets)
        if key not in cache:
            valid = all_rings
            for i, j in combinations(range(16), 2):
                diff = 0
                for t in key:
                    diff |= cols[(i+t) % 16] ^ cols[(j+t) % 16]
                valid &= diff
            cache[key] = valid.bit_count()
        total += cache[key]
        working += int(cache[key] > 0)
    assert cache[(0, 1, 2, 3)] == 256
    assert (len(cache), working, total) == (116, 800, 86016)
    assert Q(total*24*16, 2**48) == Q(63, 2**29)
    print("four inputs: 800 feasible masks, 86016 mask/ring pairs,", total*24*16, "labels")


def wide():
    # Any perfect 15-input equal-weight ring has an antipodal shift.
    # There are only 256 candidates. Pick the row of maximum output
    # to fix the signs of the 15 taps, then count all possibilities.
    rings = set()
    triples = set()
    for seed in range(256):
        word = seed | ((255-seed) << 8)
        b = signs(word)
        r = shifts(b)
        for peak, u in enumerate(r):
            dots = [sum(a*z for a, z in zip(u, x)) for x in r]
            for m in range(16):
                if len({d-x[m]*u[m] for d, x in zip(dots, r)}) == 16:
                    rings.add(word)
                    triples.add((word, peak, m))
    expected = {sum(1 << ((start+i*step)%16) for i in range(8))
                for start in range(16) for step in range(1, 16, 2)}
    assert rings == expected and len(rings) == 64 and len(triples) == 4096
    check_ring(0x7fff, 0x7f00, 0x00ff)
    print("15 taps:", len(rings), "rings,", len(triples), "peak/omission choices")


def budget():
    assert min(Q(15-k, k-1)*Q(4, 9) for k in range(4, 15)) == Q(4, 117)
    for k in range(4, 15):
        bound = Q(4, 9)*k*(1+Q(196, k-1))
        assert bound == 100 + Q(4, 9)*(15-k)**2/(k-1)
        assert bound + Q(k, 32) > 100 + Q(15, 32)
    assert Q(4, 9)*340 > 100 + 11*4
    assert Q(4096*2, 2**48) == Q(1, 2**35)
    print("equal inputs, price 1/32: unique optimal width 15")


if __name__ == "__main__":
    budget()
    four()
    four_masks()
    wide()
