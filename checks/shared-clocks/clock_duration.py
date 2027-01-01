"""Rational margins for CLOCK_DURATION and a separate J=1 illustration."""
from fractions import Fraction as F
from math import exp, fsum, sin, sqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

A = F(1, 100000)
d = F(1, 10**6)
r = F(1, 12)
lo, hi = F("1.041"), F("1.12")
growth = F("1.0001")
assert 1/(1-4*A)/(1-d) <= growth
assert 1/(1-96*A) <= F("1.001")
assert 1+r <= lo**2 and 1+3*r <= hi**2
assert 1+3*r/(1-2*A) <= F("1.121")**2
assert 36*(lo-1)*growth < F("1.49")
assert 36*(hi-1)*growth < 5 and (hi-1)*growth < F(".121")
assert 36**2*F(".121")*(hi-1)*(10*A+4*(growth-1)) < F(".1")**2
loss = 36*d*72*F("1.001")*hi**3
gain = 36*(1-6*A)*F(".24")/(4*F("1.121"))
assert gain > F("1.92") and loss < F(".004")
print("Exact checks passed. Leading coefficient > 1.92, root correction < 0.004.")
print("Guaranteed trace distance >= 0.00000163.")


def phase(a, ratio, d0):
    # J=1. Rationalise the root difference to avoid subtracting large carriers.
    w = ratio*exp(4*a)/2
    z = d0*exp(-6*a)*w
    bare = 1+ratio/2+w
    return 36*exp(-6*a)*w/(1+z)/(sqrt(bare)+sqrt(bare-z/(1+z)))


def distance(n, d0, ratio):
    step = float(A)/n
    def gap(a):
        return phase(a, 3*ratio, d0)-phase(a, ratio, d0)
    return abs(sin(step*fsum(gap((i+.5)*step) for i in range(n))/2))


for power in (6, 9, 12):
    for ratio in (.08, 1/12):
        val = distance(128, 10**(-power), ratio)
        assert abs(val-distance(256, 10**(-power), ratio)) < 1e-15
        assert val > 1.63e-6
        print(f"J=1 illustrative d0=1e-{power}, r={ratio:.6f}, distance={val:.9g}")
