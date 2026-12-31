"""Enumerate all phases and masks, then check the full successor law."""
from collections import Counter
from fractions import Fraction as F
from verify_capture_bond import component
from verify_cycle_inheritance import food, types, odd, z
from verify_arrival_cycle import arrivals

s = 1-F(1, 2**14)
m = 1-z/2
p = F(30682196562332275794469, 30695706536597443666469)
pool = [(p if i in odd else 1-p)/8 for i in types]
child = [F(0)]*16
for i in types:
    errors = arrivals(4, i)
    enabled = Counter()
    for x, e in enumerate(errors):
        flips = sum(1 << j for j in range(4)
                    if e & (1 << j) and e & (1 << ((j-1) % 4)))
        new = errors[x ^ flips]
        assert new.bit_count() <= e.bit_count()
        if e == 15:
            assert flips == 15 and new == e
        enabled[15 ^ new] += F(1, 16)
    if i in odd:
        assert enabled == {15 ^ (1 << j): F(1, 4) for j in range(4)}
    else:
        assert enabled == {15: F(5, 8), 5: F(1, 8), 10: F(1, 8), 0: F(1, 8)}
    assert sum(k.bit_count()*v for k, v in enabled.items()) == 3
    components = Counter({1: 1-food[i]})
    for links, mass in enabled.items():
        for held in types:
            if held & ~links:
                continue
            prob = s**held.bit_count()*(1-s)**(links ^ held).bit_count()
            components[component(held)] += food[i]*mass*prob
    assert sum(components.values()) == 1
    for keep, prob in components.items():
        for donor in types:
            child[(i & keep) | (donor & (15 ^ keep))] += pool[i]*prob*pool[donor]
assert child == pool
w = sum(v*g for v, g in zip(pool, food))
assert (184-6*s)*w > 184*m and (200-6*s-F(1, 2))*w > 200*m
print('Stationary odd share', float(p), 'fee ceilings',
      [float(f*(1-m/w)-6*s) for f in (184, 200)])
