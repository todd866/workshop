"""Compare feedback and preallocation on the same stationary supply."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product

z = F(41801, 640000)
m = 1-z/2


def capture(r):
    p = (1-r*(1-z))/(2-r*(2-z))
    assert p == p*r+(1-r*(p+(1-p)*(1-z)))/2
    return p+(1-p)*(1-z)


def advance(states):
    out = [F(0)]*4
    for k, prob in enumerate(states):
        if k == 3:
            out[3] += prob
        else:
            out[k] += prob/2
            out[k+1] += prob/2
    return out


states = [F(1), F(0), F(0), F(0)]
cost = 0
for cap in range(1, 185):
    cost += 1-states[3]
    states = advance(states)
    r = states[3]
    assert cost >= 6*r
    assert (183-cost)*capture(r) < 183*m
    assert ((184-cost)*capture(r) > 184*m) == (cap >= 23)
    if cap == 23:
        assert cost == F(12582761, 2097152)
        assert r == F(8388331, 8388608)
        assert (400-2*cost)*capture(r) > 400*m
        print('Cap 23', float(cost), float(r), 'extra fee per attempt below',
              float(184*(1-m/capture(r))/cost-1))

# At 715 or less, 24 attempts already cost more than all possible gain.
assert 715*(1-m) < 24
best = None
tested = 0
for plan in combinations_with_replacement(range(24), 4):
    n = sum(plan)
    if not 0 < n < 24:
        continue
    tested += 1
    r = F(0)
    for mask in product((0, 1), repeat=4):
        if sum(mask) < 3:
            continue
        ways = 1
        for k, hit in zip(plan, mask):
            ways *= 2**k-1 if hit else 1
        r += F(ways, 2**n)
    w = capture(r)
    if w > m:
        item = (n*w/(w-m), plan)
        if best is None or item < best:
            best = item
assert best[1] == (5, 5, 5, 5) and 714 < best[0] < 715
print('Static allocations', tested, 'best', best[1], float(best[0]))
