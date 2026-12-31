"""Enumerate actual attempt histories by merging equal sets of held bonds."""
from collections import defaultdict
from fractions import Fraction as Q

z = Q(41801, 640000)
m = 1-z/2


def replay(n, k, mode):
    dist, cost = {0: Q(1)}, Q(0)
    for t in range(n):
        if t == k and mode == 'drop':
            merged = defaultdict(Q)
            for state, p in dist.items():
                merged[state & 3] += p
            dist = merged
        for edge in (1, 2, 4 if t < k or mode == 'fixed' else 8):
            after = defaultdict(Q)
            for state, p in dist.items():
                if state & edge:
                    after[state] += p
                else:
                    cost += p
                    after[state] += p/2
                    after[state | edge] += p/2
            dist = after
    assert sum(dist.values()) == 1
    r = sum(p for state, p in dist.items() if state.bit_count() >= 3)
    return r, cost, 4*cost*(m-r*(1-z))/(r*z*z)


for n in range(2, 25):
    f, c, price = replay(n, n, 'fixed')
    signs = set()
    for k in range(1, n):
        r, d, keep = replay(n, k, 'keep')
        u, e, drop = replay(n, k, 'drop')
        s = 1-Q(1, 2**n)
        a, b = 1-Q(1, 2**k), 1-Q(1, 2**(n-k))
        assert f == s**3 and c == 6*s
        assert r-f == 2*s*(1-s)*a*b and d-c == 2*a*b
        assert e == d and u == s*s*b and drop > price
        signs.add((keep > price)-(keep < price))
        if 2*k == n and n in (4, 16):
            values = tuple(int(x)+1 for x in (price, keep, drop))
            assert values == {4: (1263,965,3373), 16: (184,245,274)}[n]
    print(n, sorted(signs))
