"""Rational certificates and synthetic impact tests for CLOCK_RAY_DOCK.md."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import cos, pi, sin, sqrt
from check_ray_filter import SPECTRA

D = 4096
W = F(919359,2621440)
BASE = F(183099,524288)


def group(harmonics):
    out = defaultdict(F)
    for (i,j,k), c in harmonics:
        out[i+j+k, j+2*k] += c
    return out


def envelope(a,b):
    if b == 0:
        return F(0)
    if b < 0:
        a,b = -a,-b
    return F(1,max(1,3*(a+b))**2)


def certificate():
    budget = F()
    for r, h in enumerate(SPECTRA):
        table = group(h)
        assert 4096*table[0,0] == (248 if r == 0 else 2496)
        if r:
            # Distinct nonzero terms on a given pair cannot coalesce.
            assert len([x for x in table.values() if x]) == sum(bool(c) for _,c in h)
        variance = sum(c*c*envelope(a,b) for (a,b),c in table.items())
        print("variance ceiling", r, variance)
        budget += (F(1,10) if r == 0 else F(2,15))*variance
    net = W-BASE-budget-F(1,5472)
    print("loss",budget,"net edge",net,float(net),"with error",float(net-F(1,5120)))
    assert net > F(1,4500) and net-F(1,5120) > F(1,32000)
    return budget


def modes():
    # Exact autocorrelation of the full series spectrum along (1,-2,1).
    h = {m:int(c*4096) for m,c in SPECTRA[0]}
    assert all(h[m] == c*4096 for m,c in SPECTRA[0])
    def along(t):
        return sum(c*h.get((i+t,j-2*t,k+t),0) for (i,j,k),c in h.items())
    assert [along(t) for t in range(1,4)] == [87808,784,0]
    assert 32*4096-along(1)-4*along(2) == 40128
    print("unattenuated overlap",along(1),along(2))


def swap(v,r):
    a,b,c = v
    s = a-2*b+c
    h = (s-r)/6
    return (a-h,b+2*h,c-h),s


def kinetic(v,r):
    return sum(x*x for x in v)/2+r*r/12


def impacts():
    count = 0
    for i,j,k in product(range(9), repeat=3):
        x = (1+F(i,8),2+F(j,8),6+F(k,8))
        v,s = swap(x,0)
        assert swap(v,s) == (x,0)
        assert kinetic(x,0) == kinetic(v,s)
        assert 0 < v[0] and v[1] >= 2*v[0] and v[0]+v[2] == 2*v[1]
        assert 1 <= s <= 5 and F(s*s,4800*sum(t*t for t in x)) <= F(1,10944)
        for gap in (F(1,100),F(2,5),F(99,100)):
            # Distance unit is a turn. Reverse at a common later time.
            t = gap/s
            stop = tuple(a*t+b*(2-t) for a,b in zip(x,v))
            assert stop[0]-2*stop[1]+stop[2] == gap
            assert gap+s*(2-t) == 2*s
            assert tuple(a-b*(2-t)-c*t for a,b,c in zip(stop,v,x)) == (0,0,0)
            count += 1
    print("reversed impacts", count)


def readout(q,delta):
    mean = 0.
    for r,h in enumerate(SPECTRA):
        table = defaultdict(complex)
        for (i,j,k),c in h:
            a,b = i+j+k,j+2*k
            t = pi*(a+b*q)
            table[a,b] += (float(c)*complex(cos(k*delta),sin(k*delta)) *
                           (sin(t)/t*complex(cos(t),sin(t)) if abs(t)>1e-12 else 1.))
        rate = table[0,0].real - sum(abs(x)**2 for x in table.values())/2
        mean += (0.2 if r == 0 else 4/15)*rate
    return mean


def controls(budget):
    # Numerical trials are separate from the rational bound above.
    cases = [(i/40,delta) for i in range(40,401) for delta in (0.,0.125,0.5)]
    for q,delta in cases:
        assert readout(q,delta) >= float(W-budget)-delta**2/1280-1e-13
    assert readout(0,0) < float(BASE) and readout(3,pi) < float(BASE)
    assert abs(readout(3,0)-float(W)) < 1e-13
    print("response checks",len(cases),"controls",readout(0,0),readout(3,pi))
    for q in (1,1.17,1.5,sqrt(3),2,2.99,3,6.4):
        f0,f1,f2 = (readout(q,delta)*5*D**2 for delta in (0,pi/2,pi))
        c,b,d = (f0+2*f1+f2)/4,(f0-f2)/2,(2*f1-f0-f2)/4
        assert b-4*d > 40128-1e-6 and d > -1e-6
        for delta in (0.37,0.8,1.1,2.7):
            assert abs(readout(q,delta)-(c+b*cos(delta)-d*cos(2*delta))/(5*D**2)) < 2e-14


if __name__ == "__main__":
    assert __debug__, "Enable assertions"
    modes()
    controls(certificate())
    impacts()
