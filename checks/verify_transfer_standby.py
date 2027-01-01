"""Exact cohort checks, using the original two-probe payoff table."""
from fractions import Fraction as Q
from math import comb


def advantage(k, n, served):
    duplicate = Q(1, k)
    alarm = served / n
    assert 0 <= alarm <= duplicate / 2
    free = duplicate * 384 + (1 - duplicate) * 480
    gross = (duplicate - alarm) * 384 + alarm * Q(19, 20) * 420
    gross += (1 - duplicate) * 480
    return n * k * ((1 - Q(1, 4*n)) * gross - free)


for k in range(2, 129):
    for n in (1, 16*k-3, 16*k-2, 32*k):
        assert (advantage(k, n, Q(n, 2*k)) > 0) == (n >= 16*k-2)
    n = 32*k
    p = Q(1, 2*k)
    low = [comb(n, x) * p**x * (1-p)**(n-x) for x in range(10)]
    wins = []
    for cap in range(7, 11):
        m = cap - sum((cap-x)*low[x] for x in range(cap))
        value = advantage(k, n, m)
        assert value == (15*k-Q(15, 128))*m - 120*k + 24
        if cap == 9:
            assert m >= Q(59, 7) and value > 0
        if cap == 8:
            assert (value > 0) == (k <= 98)
        if cap == 7:
            assert value < 0
        if value > 0:
            wins.append(cap)
    if k == 2 or wins != prior:
        print("from k =", k, "profitable caps among 7 to 10:", wins)
    prior = wins
print("127 pools, 508 uncapped and 508 capped comparisons passed")
