"""Exact decision risks and squared noise margins for a shared real path."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product


def risks(channel):
    errors = []
    for i in range(2):
        table = defaultdict(lambda: [0, 0])
        for x, y, z, u, v in product((-1, 1), repeat=5):
            wanted = (x, y)[i]
            mass = 3 ** ((z, u, v).count(1))
            obs = (wanted*u, wanted*v, channel(z*x, z*y))
            table[obs][int(wanted > 0)] += mass
        assert sum(map(sum, table.values())) == 256
        errors.append(F(sum(map(min, table.values())), 256))
    return tuple(errors)


def check():
    base, full, half = F(1, 4), F(5, 32), F(13, 64)
    assert risks(lambda x, y: 0) == (base, base)
    assert risks(lambda x, y: 2*x+y) == (full, full)
    assert risks(lambda x, y: x) == (full, base)
    assert risks(lambda x, y: x+y) == (half, half)
    # Enumerate all deterministic binary encoders on the two noisy signs.
    scores = []
    for values in product((0, 1), repeat=4):
        code = dict(zip(product((-1, 1), repeat=2), values))
        scores.append(sum(risks(lambda x, y: code[x, y]))/2)
    assert min(scores) == half
    count = 0
    for a in range(1, 101):
        for b in range(a+1):
            r2 = F(min(b, a-b)**2, a*a+b*b)
            assert r2 <= F(1, 5)
            assert (r2 == F(1, 5)) == (a == 2*b)
            count += 1
    def gain(q, e):
        return (1-2*q)*(base-e)-F(3, 128)
    assert gain(F(1, 3), full) == F(1, 128)
    assert gain(F(1, 3), half) == -F(1, 128)
    assert gain(F(3, 8), full) == 0
    print(count, "mixers, 16 binary encoders, 4 channel controls passed")


if __name__ == "__main__":
    check()
