"""Finite Fourier checks and numerical controls for CLOCK_RAY_ORDER.md."""
from fractions import Fraction as F
from itertools import product
from math import ceil, cos, floor, pi, prod, sin, sqrt


def response(n, d):
    # Restrict the last rotor using the collective relation. Nine equally
    # spaced values integrate every free angle exactly up to roundoff.
    gate = [((1+cos(2*pi*j/9))/2)**2 for j in range(9)]
    last = [((1+cos(2*pi*j/9-d))/2)**2 for j in range(9)]
    total = 0.
    for x in product(range(9), repeat=n-1):
        index = sum(x[::2])-sum(x[1::2])
        total += prod(gate[j] for j in x)*last[index % 9]
    return total/9**(n-1)


def spectral(n):
    weights = (6,4,1)
    # Eliminate the last coordinate, check cancellation on each free angle.
    coeff = [0]*5
    for row in product(range(-2,3), repeat=n):
        if all(row[j]+(-1)**j*row[-1] == 0 for j in range(n-1)):
            coeff[row[0]+2] += prod(weights[abs(i)] for i in row)
    assert coeff == [1,4**n,6**n,4**n,1]


def retention(stops):
    h = 2*pi/stops
    return (1+sin(h)/h)/2


def main():
    for n in (4,6,8):
        spectral(n)
    for n in (4,6):
        for d in (0,.23,1.57,2.71,pi):
            check = (6**n+2*4**n*cos(d)+2*cos(2*d))/16**n
            assert abs(response(n,d)-check) < 3e-14
    print("exact spectra 4,6,8 and ten independent gate averages passed")
    for n in range(4,102,2):
        a,b = F(2,3)**n,F(1,6)**n
        assert 256*b <= a <= F(1,5)
        assert 1-2*(a+b) >= F(1,2) and 1+2*(a+b) <= F(3,2)
        assert 2*a-8*b >= 3*a/2 and 2*a+8*b <= 5*a/2
        assert (1-a/16)*(1+a/8) >= 1+a/20
        if n > 40:
            continue
        m = ceil(8/sqrt(float(a)))
        low = floor(1/sqrt(12*float(a)))
        assert a*m*m >= 64 and (m-1)**2*a < 64
        assert 12*a*low**2 <= 1 < 12*a*(low+1)**2
        left,right = 1,m
        while right-left > 1:
            mid = (left+right)//2
            if retention(mid)*(1+float(a)) > 1:
                right = mid
            else:
                left = mid
        assert retention(left)*(1+float(a)) <= 1 < retention(right)*(1+float(a))
        assert low < right <= m
        if n in (4,8,12,20,40):
            print("order, coarse cap, first local growth (float), sufficient",n,low,right,m)
        for width in (.2,1.,1.9,3.04):
            x,t,s = (sin(j*width)/(j*width) for j in (1,2,3))
            selected = (x+float(a)*x*(1+t)+float(b)*t*(x+s))/(1+2*float(a)*x*x+2*float(b)*t*t)
            assert retention(m)*selected >= min(.5,x*(1+float(a)/20))-1e-14
            if low:
                assert retention(low)*selected <= x*(1-1/(12*low**2))+1e-14
    print("49 rational coefficient checks and 76 arc cases passed")


if __name__ == "__main__":
    assert __debug__, "Enable assertions"
    main()
