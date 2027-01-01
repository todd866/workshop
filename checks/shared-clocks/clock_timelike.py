"""Independent checks of the timelike clock bounds. Standard library only."""
from fractions import Fraction as F
from itertools import product
from math import cos, exp, log, pi, sin, sqrt
from random import Random


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def covariance(n, v, shared):
    # X covariance v I + shared 11^T and minimum conjugate noise.
    xx = [[v*(i == j)+shared for j in range(n)] for i in range(n)]
    pp = [[((i == j)-shared/(v+n*shared))/(4*v) for j in range(n)] for i in range(n)]
    for i, row in enumerate(xx):
        for j, col in enumerate(pp):
            assert 4*dot(row, col) == (i == j)
    return xx, pp


def algebra():
    # Exhaustively check the four-block signed form, using scalar projections
    # and an independent evaluation of all six pair contributions.
    a, b = (1, 1, -1, -1), (-1, 1, 1, -1)
    count = 0
    for z in product(range(-4, 5), repeat=4):
        comm4 = sum((a[i]*b[j]-a[j]*b[i])*(1+z[i]*z[j])
                    for i in range(4) for j in range(i+1, 4))
        x, y, u, v = z
        slack8 = 2*(comm4-4) + 4*dot(z, z) - sum(z)**2
        assert slack8 == 2*(x-v)**2+(x-v+y-u)**2+2*(y+u)**2 >= 0
        count += 1
    print(count, "exact signed Gram identities")


def finite_states():
    v, shared = F(1, 50), F(2, 25)
    print(" n     D joint        D separable     sum squared coupling    visibility at t=1")
    for n in (2, 3, 4, 8, 16, 32):
        xx, pp = covariance(n, v, shared)
        d = sum(map(sum, pp))
        assert d == n/(4*(v+n*shared))
        assert all(xx[i][i] == F(1, 10) for i in range(n))
        # Same complete X distribution from independent squeezers plus
        # a common classical displacement with variance shared.
        sep_x, sep_p = covariance(n, v, F(0))
        assert all(xx[i][j] == sep_x[i][j]+shared for i in range(n) for j in range(n))
        ds = sum(map(sum, sep_p))
        assert ds == n/(4*v)
        if n == 2:
            assert d == F(25, 9) and ds == 25
            assert F(1, 5)*(4*d+2) == F(118, 45) < 4 <= F(1, 5)*(4*ds+2)
        print(f"{n:2}    {str(d):>8}       {str(ds):>8}              {n*n:5}              {exp(-0.05):.6f}")
    # Partially transposed symplectic eigenvalue in the two-species example.
    assert v/(4*(v+2*shared)) == F(1, 36)
    print("Two species: squared smallest PT symplectic eigenvalue = 1/36 (threshold 1/4)")


def separable():
    # Local covariance from two canonical generators. Per species choose
    # G = source * P, Y1 = Q, Y2 = Q+P, [Q,P]=i. Overall sign is immaterial.
    rng = Random(167)
    cases = 0
    for n in (2, 3, 7):
        # s is the unit source direction with rational coordinates.
        raw = [F(rng.randrange(1, 11), 10) for _ in range(n-1)]
        norm2 = dot(raw, raw)
        s = [2*x/(1+norm2) for x in raw]+[(1-norm2)/(1+norm2)]
        assert dot(s, s) == 1
        for _ in range(100):
            # Optimize readout polarizations with fixed projection 1.
            D, R, S = F(0), F(0), F(0)
            for si in s:
                v = F(rng.randint(1, 18), rng.randint(1, 18))
                c = F(rng.randint(-15, 15), 10)
                p = (F(1, 4)+c*c)/v
                D += si*si*p
                R += si*si/v
                S += si*si/(v+p+2*c)
            assert (1/R+1/S)*(4*D+2) >= 4
            cases += 1
    print(cases, "exact separable preparations obey the witness")


def history():
    # Ordered discrete Weyl pulses. Compare direct trace over every earlier
    # sign branch against the factorized channel for two field directions.
    rng = Random(625)
    us = [(rng.uniform(-1, 1), rng.uniform(-1, 1)) for _ in range(12)]
    total = 0
    for j, u in enumerate(us):
        angles = [dot(u, v)/2 for v in us[:j]]
        direct = 0j
        for signs in product((-1, 1), repeat=j):
            phi = dot(signs, angles)
            direct += complex(cos(phi), sin(phi))
            total += 1
        factor = 1.
        for x in angles:
            factor *= cos(x)
        assert abs(direct/2**j-factor) < 1e-12
    print(total, "prior sign branches traced")
    # For one direction and even n, singular values of the sign matrix
    # give a covariance attaining the Gaussian finite-block optimum.
    print(" n   least possible maximum variance   resonant fringe upper bound")
    for n in (2, 4, 16, 64, 256, 1024):
        angles = [(2*j+1)*pi/(2*n) for j in range(n)]
        v = sum(abs(cos(x)/sin(x)) for x in angles)/(2*n)
        assert v+1e-12 >= log(n)/log(4)/4
        print(f"{n:4}           {v:10.6f}                      {exp(-pi*v):10.6f}")


if __name__ == "__main__":
    algebra()
    finite_states()
    separable()
    history()
