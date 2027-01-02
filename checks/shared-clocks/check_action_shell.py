"""Exact static-shell checks. Units G=c=1. Python 3.10+."""
from fractions import Fraction as F


def score(n):
    return n*max(F(0), 1/(1+F(n,10)**2)-F(12,25)*F(n,10))


def check(N, R):
    M = R*(1-N*N)/2
    U = R*(1-N)
    w = N/R
    E = M/10000
    assert (R/N)**2 >= 27*M*M
    assert (R/N)**2 == 27*M*M or R != 3*M
    assert R/N-4*U == R/N*(2*N-1)**2
    assert (R/N == 4*U) == (N == F(1,2))
    assert ((1-N)/(4*N) <= 1) == (N >= F(1,5))
    # n >= 21 cannot fund a reset.
    best = max((score(n)*w/10, n) for n in range(22))
    assert best == (F(7,25)*w, 5)
    return best[0], 2*E/w


if __name__ == "__main__":
    for i in range(200,1000):
        N = F(i,1000)
        for R in (2/(1-N*N), 1/(1-N)):
            v, J = check(N,R)
            for c in (F(1,10**6), F(37)):
                assert check(N,c*R) == (v/c, J*c*c)
    print("1600 geometries and 3200 rescalings passed")
    # Compare the two best grid points in the alternative mass conventions.
    for proper in (False, True):
        def speed(i):
            N = F(i,1000)
            return N*(1-N) if proper else N*(1-N*N)/2
        print("fixed", "proper" if proper else "ADM", max(range(200,1000),key=speed), "/1000")
