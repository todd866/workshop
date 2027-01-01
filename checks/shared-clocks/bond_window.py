"""Deterministic discretisation of the continuous-trait example in KIT_BOND.md.
The exact certificates live in kit_bond.py. This file is a numerical control.
"""
from fractions import Fraction as Q
from math import fsum
from kit_bond import N, D, rows


def mm(a, b):
    # Nonnegative four-by-four substochastic kernels, in row convention.
    return [[x*t+y*u+z*v+w*s for t, u, v, s in zip(*b)] for x, y, z, w in a]


def intact(a, b, m):
    # Keep only loading, unloading and joint transactions.
    full = rows(a, b)
    k = 2-a-b
    kept = [[0, 4, 4, k], [4, 0, 0, 4], [4, 0, 0, 4], [4*k, 4, 4, 0]]
    t = [[v/sum(q) for v in row] for row, q in zip(kept, full)]
    assert m >= 1 and m & (m-1) == 0
    for _ in range(m.bit_length()-1):
        t = mm(t, t)
    return sum(t[0])


def check():
    # With two private outlets, the first escape from 00 has probability 1/3.
    assert intact(Q(1), Q(1), 1) == Q(2, 3)
    assert intact(Q(0), Q(0), 8) == 1
    for a in (Q(0), Q(1, 2), Q(1)):
        for b in (Q(0), Q(1, 3), Q(1)):
            # Two steps from empty, classified by state after first step.
            z = list(map(sum, rows(a, b)))
            expected = (4*Q(8, z[1])+4*Q(8, z[2])+(2-a-b)*Q(8+4*(2-a-b), z[3]))/z[0]
            assert intact(a, b, 2) == expected


def run(n, last):
    # Midpoint quadrature on cells with edges (i/n)^2. No atom at zero.
    a = [(i*i+(i+1)**2)/(2*n*n) for i in range(n)]
    p = [(2*i+1)/(n*n) for i in range(n)]
    w = [[N(x, y)/D(x, y) for y in a] for x in a]
    result = []
    for g in range(1, last+1):
        z = [v*(row[i]+sum(x*y for x, y in zip(row, p)))/2
             for i, (v, row) in enumerate(zip(p, w))]
        mass = fsum(z)
        p = [v/mass for v in z]
        if g not in (32, 128, 512, 2048):
            continue
        mean = g*fsum(x*v for x, v in zip(a, p))
        # Omitted pair mass is bounded by twice the trimmed tail.
        keep = [(x, v) for x, v in zip(a, p) if v > 1e-14]
        assert 1-fsum(v for x, v in keep) < 1e-10
        clone = fsum(v*intact(x, x, g) for x, v in keep)
        mixed = fsum((1 if i == j else 2)*v*u*intact(x, y, g)
                     for i, (x, v) in enumerate(keep)
                     for j, (y, u) in enumerate(keep[:i+1]))
        result.append((mean, (clone+mixed)/2))
        print(n, g, *(round(v, 8) for v in result[-1]))
    return result


if __name__ == '__main__':
    check()
    k, rate = Q(3, 20), Q(17, 60)
    limit = (k/(k+2*rate)+(k/(k+rate))**2)/2
    print('limits', 1/k, limit, float(limit))
    coarse = run(96, 512)
    fine = run(192, 512)
    for (x, y), (u, v) in zip(coarse, fine):
        assert abs(x-u) < .05 and abs(y-v) < .004
    assert abs(fine[-1][0]-float(1/k)) < .35
    assert abs(fine[-1][1]-float(limit)) < .012
