"""Exact impact/accounting checks and independent numerical controls, CLOCK_RAY_PASS.md."""
from fractions import Fraction as F
from itertools import product
from math import cos, pi, sin

from check_ray_dock import D, certificate, kinetic, modes, readout, swap


def normal(v):
    return v[0] - 2*v[1] + v[2]


def hit(a, b):
    return swap(a, normal(b))[0], swap(b, normal(a))[0]


def flow(x, v, t):
    return tuple(p + t*w for p, w in zip(x, v))


def route_checks():
    # Coordinates are turns on the cover. The incoming magnitudes here are raw.
    p = (F(1), F(3), F(5))
    count = 0
    for i, j, k, sign, phase, cells in product(range(5), range(5), range(5),
                                               (-1, 1), range(7), (1, 8, 2048)):
        a = (1+F(i,4), 2+F(j,4), 6+F(k,4))
        b = (1+F(k,4), 2+F(i,4), 6+F(j,4))
        x = F(phase, 7)
        if sign < 0:
            a = swap(a, -normal(a))[0]
        u, v = normal(a), normal(b)
        origin = F(3, 13*cells)
        gap = sign*((sign*(origin-x)) % F(1,cells))
        assert gap/u > 0 and ((x+gap-origin)*cells).denominator == 1
        t1, t2, t3 = F(1,3)/abs(u), gap/u, F(1,5)/v
        start = (x, x-t1*u, x+gap, x+gap-(t1+t2+t3)*v)
        r = flow(start, (0,u,0,v), t1)
        assert r[0] == r[1]
        p1, first = hit(p, a)
        s = flow(r, (normal(p1),normal(first),0,v), t2)
        assert s[0] == s[2]
        p2, out = swap(p1, 0)
        end = flow(s, (normal(p2),normal(first),out,v), t3)
        assert end[0] == end[3] == x+gap and end[1] == x
        p3, second = hit(p2, b)
        assert (normal(p3),normal(first),out,normal(second)) == (v,0,u,0)
        assert kinetic(p3,out)+kinetic(first,0)+kinetic(second,0) == (
            kinetic(p,0)+kinetic(a,0)+kinetic(b,0))
        assert hit(p3, second) == (p2,b) and swap(p2,out) == (p1,0)
        assert hit(p1, first) == (p,a)
        back = flow(flow(flow(end, (0,0,out,v), -t3), (u,0,0,v), -t2),
                    (0,u,0,v), -t1)
        assert back == start
        count += 1
    print("reversed three-contact histories", count)


def margins():
    gain = F(40128, 2*41943040)
    rho = 1 - F(44,7*2048)**2/12
    assert rho*(1+gain/400) > 1+F(1,3000000)
    assert F(1,4500)-(1-F(19,20)**2)/640 > F(1,15000)
    assert (1+F(32*D+4*784, 5*D**2)/F(34,100))/2 < F(503,1000)
    print("lower fractional growth", float(rho*(1+gain/400)-1))


def controls():
    # Mirror-symmetric angular mixtures. Integrate the first two moments of
    # the actual one-turn response from RayDock by reconstructing its harmonics.
    count = 0
    for speed in (1,1.17,1.5,2.98,3,5.3):
        x,y,z = (readout(speed,d)-1/5472 for d in (0,pi/2,pi))
        c,b,e = (x+2*y+z)/4,(x-z)/2,(2*y-x-z)/4
        for a in (pi/100, pi/5, pi/2, 0.97*pi):
            for mass in (0.01,0.2,0.99,1):
                def moment(n):
                    return mass*sin(n*a)/(n*a)
                m,t,h = map(moment,(1,2,3))
                fit = c+b*m*m-e*t*t
                post = (c*m+b*m*(1+t)/2-e*t*(m+h)/2)/fit
                assert (1+t)/2 - m*m >= (1-m)**2/2 - 1e-14
                assert post/2 <= .503*m
                for cells in (2048,4096):
                    angle = 2*pi/cells
                    new = post*(1+sin(angle)/angle)/2
                    assert new >= min(.95,(1+1/3000000)*m)
                    count += 1
    print("numerical first-moment checks",count)


if __name__ == "__main__":
    assert __debug__, "Enable assertions"
    certificate()
    modes()
    margins()
    route_checks()
    controls()
