"""Python 3.10+, exact ring transitions and harmonic equations."""
from fractions import Fraction as F
from itertools import product

cost = F(1, 16)


def rates(bits, p, u, other):
    # Enumerate both directions and both service choices for each source.
    n = len(bits)
    up = down = F(0)
    for i, source in enumerate(bits):
        for direction in (-1, 1):
            target = bits[(i+direction) % n]
            if target == source:
                continue
            for sign, weight in ((1, 1-other), (-1, other)):
                partner = bits[(i+sign*direction) % n]
                success = p if partner and source else u
                rate = weight*(1+success-cost*source)/2
                if source:
                    up += rate
                else:
                    down += rate
    return up, down


def chance(n, p, u, other):
    a = 1+u
    t = a/(a-cost)
    r = a/(a-cost+other*(p-u))
    tail = n-1 if r == 1 else (1-r**(n-1))/(1-r)
    return 1/(1+t*tail)


count = 0
for p, u, other in product((F(1, 4), F(3, 4), F(1)), (F(0), F(1, 10)),
                            (F(0), F(1, 4), F(1, 2), F(1))):
    for n in range(3, 10):
        for bits in product((0, 1), repeat=n):
            boundaries = sum(a != b for a, b in zip(bits, bits[1:]+bits[:1]))
            if boundaries != 2:
                continue
            k = sum(bits)
            up, down = rates(bits, p, u, other)
            assert down == 1+u
            assert up == 1+u-cost+(k > 1)*other*(p-u)
            count += 1
        # Recover the fixation function by propagating differences from zero.
        values = [F(0), chance(n, p, u, other)]
        for k in range(1, n):
            up, down = rates((1,)*k+(0,)*(n-k), p, u, other)
            values.append(values[-1]+down*(values[-1]-values[-2])/up)
        assert values[-1] == 1
        assert all(a < b for a, b in zip(values, values[1:]))
print(count, "oriented interval states across parameter settings")

assert F(83, 88)**999 < F(1, 10**25)
for other in (F(0), F(1, 2)):
    prob = chance(1000, F(1, 4), F(1, 10), other)
    print("boundary example", other, float(prob))
assert chance(1000, F(1, 4), F(1, 10), F(1, 2)) > F(1, 96)
# Exact critical case, first step remains disadvantaged.
assert chance(1000, F(1, 4), F(0), F(1, 4)) == 1/(1+999*F(16, 15))
