"""Donor mixing without a test of the recipient's compatibility."""
from collections import Counter
from fractions import Fraction as F
from verify_cycle_inheritance import food, initial, limit, types, z


def combine(parent, donor, mask):
    return (parent & (15 ^ mask)) | (donor & mask)


# Every nonempty proper transfer, even with donor parity held fixed.
for mask in range(1, 15):
    for parent in types:
        for parity in (0, 1):
            counts = Counter(combine(parent, d, mask).bit_count() % 2
                             for d in types if d.bit_count() % 2 == parity)
            assert counts == {0: 4, 1: 4}

# Recombine two independent selected groups by replacing the first two links.
# Test a complete exchange lineage against intact descendants with a fee.
mixed = initial.copy()
intact = initial.copy()
m = 1-z/2
first = {}
for n in range(1, 101):
    selected = [x*w for x, w in zip(mixed, food)]
    total = sum(selected)
    mixed = [F(0)]*16
    for i in types:
        for j in types:
            mixed[combine(i, j, 3)] += selected[i]*selected[j]/total
    assert mixed == [m**n/16]*16
    intact = [x*w for x, w in zip(intact, food)]
    for fee in [F(0), F(1, 100), F(1, 50), F(3, 100), z/2, F(1, 25)]:
        ratio = sum(intact)*(1-fee)**n/sum(mixed)
        r = (1-fee)/m
        assert ratio == (r**n + (r*(1-z))**n)/2
        if ratio > 1:
            first.setdefault(fee, n)
        if fee >= z/2:
            assert ratio < 1
    if n == 1:
        assert not first
assert first == {F(0): 2, F(1, 100): 20, F(1, 50): 51}
print('First generation ahead within 100', first)

# All groups can have odd parity without being diverse. If all are
# identical, exchange then preserves parity instead of randomising it.
assert all(combine(i, i, mask) == i for i in types for mask in range(16))
for q in (F(0), F(1, 20)):
    edge = 2*(limit-q)/(1-2*q)
    assert (1-edge)*q + edge/2 == limit
    print('Copy error', q, 'critical partial exchange', float(edge))
