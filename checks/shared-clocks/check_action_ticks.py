"""Finite cyclic clocks. Phase overlaps use floating point, energies are exact."""
from cmath import exp, pi
from fractions import Fraction as Q
from itertools import combinations_with_replacement


def check_spectra(k):
    count = 0
    root = exp(-2j*pi/k)
    for levels in combinations_with_replacement(range(2*k), k):
        weights = [levels.count(i)+levels.count(i+k) for i in range(k)]
        error = max(abs(sum(root**(j*n) for n in levels)/k) for j in range(1,k))
        assert (error < 1e-10) == (weights == [1]*k)
        if weights == [1]*k:
            count += 1
            assert (2*sum(levels) == k*(k-1)) == (levels == tuple(range(k)))
            assert 2*sum(levels) >= k*(k-1)
    assert count == 2**k
    return count


def grid(q):
    # M=1, q=C/(pi*hbar*(K-1)).
    rows = {}
    for i in range(200,1000):
        lapse = Q(i,1000)
        radius = 2/(1-lapse**2)
        speed = min(lapse/radius,q)
        rows[lapse] = Q(7,25)*speed
    top = max(rows.values())
    return [n for n,v in rows.items() if v == top]


if __name__ == "__main__":
    print("perfect equal-weight spectra", sum(check_spectra(k) for k in range(2,8)))
    assert grid(Q(1)) == [Q(577,1000)]
    tied = grid(Q(9,50))
    assert Q(1,2) in tied and Q(3,5) in tied
    print("clock-limited ties", len(tied), "from", min(tied), "to", max(tied))
