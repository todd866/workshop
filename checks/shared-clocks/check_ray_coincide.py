"""Exact two-board stationary law. Python 3.10+, assertions enabled."""
from fractions import Fraction as Q
from itertools import product
from check_ray_clasp import lump
from check_ray_trip import solve

states = list(product(range(7), repeat=2))
rates = lump()


def stationary(r, u, other=None):
    # Build columns of the balance equations directly, including separate
    # latches when both are ready and a single shared reset transition.
    n = len(states)
    a = [[Q(0)]*(n+1) for _ in states]
    for src, pair in enumerate(states):
        def jump(dest, rate):
            a[states.index(dest)][src] += rate
            a[src][src] -= rate
        for pos, i in enumerate(pair):
            for speed, edges in zip((1, r if pos == 0 or other is None else other), rates[i]):
                for j, count in edges.items():
                    dest = list(pair)
                    dest[pos] = j
                    jump(tuple(dest), speed*count)
            if i == 6:
                dest = list(pair)
                dest[pos] = 0
                jump(tuple(dest), 1-u if pair == (6, 6) else 1)
        if pair == (6, 6):
            jump((0, 0), u)
    work = [row[:] for row in a[:-1]]+[[Q(1)]*(n+1)]
    for i in range(n):
        pivot = work[i][i]
        work[i] = [x/pivot for x in work[i]]
        for j in range(n):
            if j != i and work[j][i]:
                work[j] = [x-work[j][i]*y for x, y in zip(work[j], work[i])]
    v = [row[-1] for row in work]
    assert all(x > 0 for x in v) and sum(v) == 1
    assert all(sum(x*y for x, y in zip(row, v)) == 0 for row in a)
    return dict(zip(states, v))


def check(r):
    p = 1/solve(rates, r)[0]
    k = None
    for u in (Q(0), Q(1), Q(1, 4), Q(1, 2), Q(3, 4)):
        v = stationary(r, u)
        for pos in range(2):
            assert sum(x for ij, x in v.items() if ij[pos] == 6) == p
        f = v[6, 6]
        if u == 1:
            k = 1-p*p/f
            assert 0 < k < 1
        assert f == p*p/(1-u*(k or 0))
        shared = u*f
        if r == Q(1,10):
            cost = Q(9,100)
            gain = shared-u*cost
            print("u, joint rate, joint fraction, gain", *map(float, (u, shared, shared/p, gain)))
            if u:
                assert (gain > 0) == (u >= Q(3,4))
            if u == 1:
                print("p K joint", float(p), float(k), float(f))
                print("break-even", float((1-p*p/cost)/k))
    print("r, K", float(r), float(k))


if __name__ == "__main__":
    for r in (Q(1,10), Q(1,1024), Q(1,16), Q(1)):
        check(r)

    left, right = Q(1, 10), Q(1, 16)
    baseline = stationary(left, Q(0), right)
    coupled = stationary(left, Q(1), right)
    for pos in range(2):
        for state in range(7):
            def mass(v):
                return sum(x for ij, x in v.items() if ij[pos] == state)
            assert mass(baseline) == mass(coupled)
    assert coupled[6, 6] > baseline[6, 6]
    print("unequal readiness before and after", float(baseline[6, 6]), float(coupled[6, 6]))
