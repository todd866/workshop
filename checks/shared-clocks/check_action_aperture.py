"""Finite spectral checks and branch constraints in G=c=hbar=1 units."""
from fractions import Fraction as F
from math import acos, cos, pi, sqrt, fsum
from cmath import exp


def witness(n, q):
    return n+2*sum((n-k)*(-1)**k/(1+q*k) for k in range(1, n))


def bound(n, q, err):
    k = witness(n, q)
    assert k >= n*q/(2*(1+q))
    b = float(k-n*(n-1)*err)
    return sqrt(3*sqrt(3)*2*acos(1/sqrt(b))) if b > 1 else 0


def shell(dt, serial):
    # Upper construction, with a positive offset to avoid a zero mass.
    width = 2*pi/dt
    radius = dt/sqrt(3) if serial else 6*width
    offset = (radius/3-width)/2
    assert offset > 0
    for i in range(101):
        mass = offset+width*i/100
        lapse = sqrt(1-2*mass/radius)
        proper = radius*(1-lapse)
        assert abs(proper-proper**2/(2*radius)-mass) < 1e-10*radius
        if serial:
            assert radius/lapse < dt
    if not serial:
        assert radius > dt


if __name__ == "__main__":
    print("asymptotic bracket", sqrt(3*sqrt(3)*pi), sqrt(6*sqrt(3)*pi))
    for n in (16, 64, 256, 1024):
        print(n, bound(n, F(1, 10), F(0)), bound(n, F(1, 10), F(1, 100000)))
    for n in range(1, 65):
        for j in range(1, 33):
            r = F(j, 32)
            k = n+2*sum((n-i)*(-r)**i for i in range(1, n))
            assert k*(1+r)**2 == n*(1-r*r)+2*r*(1-(-r)**n)
            assert k >= n*(1-r)/2
    for n in (3, 10, 50):
        for i in range(101):
            x = pi*i/100
            power = abs(sum((-exp(1j*x))**k for k in range(n)))**2
            fourier = n+2*fsum((n-k)*(-1)**k*cos(k*x) for k in range(1, n))
            assert abs(power-fourier) < 1e-9
            assert power*cos(x/2)**2 <= 1+1e-10
    for i in range(1, 11):
        shell(sqrt(6*sqrt(3)*pi)+2**(-i), True)
        shell(2**(-i), False)
    print("2048 exact identities, 303 phase tests and 2020 branch tests passed")
