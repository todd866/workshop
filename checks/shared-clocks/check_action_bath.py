"""Exact reversible tours of finite phase-budget shells. Standard library."""
from collections import Counter
from fractions import Fraction as Q
from math import ceil


def check(k, m, x, R, two=True):
    ports = k + m + 2
    left = (1 << k) - 1
    right = ((1 << m) - 1) << k
    capacity = {}
    for s in range(1 << (k+m)):
        spare = R - ceil((s & left).bit_count()*x + (s & right).bit_count())
        assert spare >= 0
        capacity[s] = spare if two else 0

    def cross(s, j, p):
        if p == 0 and j:
            return s, j-1, 1
        if p == 1 and j < capacity[s]:
            return s, j+1, 0
        if p >= 2 and j == 0:
            bit = 1 << (p-2)
            if s & (bit-1) == 0:
                s ^= bit
        return s, j, p

    start = (0, 0, 0)
    state = start
    visits = Counter()
    seen = set()
    while state not in seen:
        seen.add(state)
        s, j, p = state
        assert 0 <= j <= capacity[s] and 0 <= p < ports
        visits[s] += 1
        a, b, c = cross(*state)
        assert cross(a, b, c) == state
        state = a, b, (c+1) % ports
    assert state == start
    assert len(seen) == ports*sum(v+1 for v in capacity.values())
    assert all(visits[s] == ports*(v+1) for s, v in capacity.items())
    for y in (x, Q(3, 2), Q(1, 2)):
        change = (visits[left]-visits[right])*(k*y-m)
        if y == x or not two:
            assert change <= 0
    return len(seen), visits[left], visits[right]


if __name__ == "__main__":
    counts = [check(k, m, x, ceil(k*x+m)+extra, two)[0]
              for x in (Q(1, 3), Q(1), Q(3, 2), Q(7, 4))
              for k in range(1, 5) for m in range(5)
              for extra in (0, 3) for two in (False, True)]
    print(len(counts), "single cycles,", sum(counts), "states checked")
    # k=3,m=4,x=1,y=3/2 gives a half-unit inversion.
    for two in (True, False):
        size, a, b = check(3, 4, Q(1), 7, two)
        print("two counters", two, "period", size, "visits", a, b,
              "mean drop", Q(a-b, 2*size))
