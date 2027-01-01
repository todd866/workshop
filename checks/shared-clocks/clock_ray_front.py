"""Rational enclosures of limiting thresholds in CLOCK_RAY_FRONT.md.
No external packages. Run with assertions enabled. Floats are for printing only.
"""
from fractions import Fraction as F
from functools import cache
from math import log, sqrt

N = 10**26


class I:
    def __init__(self, a, b=None):
        self.lo, self.hi = (a*N, a*N) if b is None else (a, b)
        assert type(self.lo) is type(self.hi) is int and self.lo <= self.hi

    def __add__(self, other):
        o = box(other)
        return I(self.lo+o.lo, self.hi+o.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        o = box(other)
        p = [a*b for a in (self.lo, self.hi) for b in (o.lo, o.hi)]
        return I(min(p)//N, -(-max(p)//N))

    __rmul__ = __mul__

    def __truediv__(self, other):
        o = box(other)
        assert o.lo > 0
        return I(self.lo*N//(o.hi if self.lo >= 0 else o.lo),
                 -((-self.hi*N)//(o.lo if self.hi >= 0 else o.lo)))

    def __rtruediv__(self, other):
        return box(other)/self

    def mid(self):
        return (self.lo+self.hi)/(2*N)


def box(v):
    return v if isinstance(v, I) else I(v)


def bracket(k):
    if k == 0:
        return I(11)/10
    # Exact residual with x=m/N. Ratios are positive for 1.1 <= x <= 1.4.
    def residual(m):
        x = F(m, N)
        t = 1/(10*x-6)
        for _ in range(k-1):
            t = 1/(10*x-7-t)
        return x-F(23, 20)-F(9, 400)/(x-F(13, 20))-t/10

    lo, hi = 11*N//10, 14*N//10
    while hi-lo > 1:
        m = (lo+hi)//2
        if residual(m) < 0:
            lo = m
        else:
            hi = m
    assert residual(lo) < 0 <= residual(hi)
    return I(lo, hi)


@cache
def state(k):
    x = bracket(k)
    # Staggered signs removed. Centre B has unnormalised amplitude 1.
    v = [3/(20*x-13), I(1)]
    if k:
        r = [1/(10*x-6)]
        for _ in range(k-1):
            r.append(1/(10*x-7-r[-1]))
        for t in reversed(r):
            v.append(v[-1]*t)
    return x, v, sum(t*t for t in v)


@cache
def coeff(k):
    x, v, p = state(k)
    y, w, q = state(k+1)
    dot = sum(t*z for t, z in zip(v, w))
    den = 1-1/(x*y)
    overlap = (1-1/(x*x))*(1-1/(y*y))*dot*dot/(p*q*den*den)
    assert 0 < overlap.lo and overlap.hi < N
    return v[-1]*v[-1]/p, overlap


def steps(a, cost, verbose=False):
    E = I(21)/121*((3-a)**2)/20
    for k in range(15):
        f, overlap = coeff(k)
        W = E*f
        if verbose:
            print(a, k, 'available', format(W.mid(), '.10g'))
        if W.hi < cost.lo:
            return k
        assert cost.hi < W.lo, 'insufficient separation'
        E = (E-cost/f)*overlap
        assert E.lo > 0
    raise AssertionError('grid exhausted')


def main():
    f0, t0 = coeff(0)
    assert f0.lo <= 9*N//10 <= f0.hi
    assert 86*N < 100*t0.lo and 100*t0.hi < 88*N
    f1, _ = coeff(1)
    f2, _ = coeff(2)
    assert 24*N < 1000*f1.lo and 1000*f1.hi < 25*N and 1000*f2.hi < N
    fee = I(1)/1000
    def loss(v):
        E = I(21)/121*((3-v)**2)/20
        return fee+(1-t0)*(E-fee/f0)
    small, large = loss(2), loss(-2)
    print('first link break-even', small.mid(), large.mid())
    assert small.hi < 2*N//1000 and large.lo > 29*N//1000
    assert steps(2, I(1)/1000, True) == 1
    assert steps(-2, I(1)/1000, True) == 2
    for i in range(1, 15):
        cost = I(1)/(10**i)
        weak, strong = steps(2, cost), steps(-2, cost)
        assert strong >= weak
        print('fee 10^-%d:' % i, weak, strong)
    # Check the infinite root without evaluating a radical in floating point.
    # At x, u=10*(x-1.15-.0225/(x-.65)) must be the small fixed point.
    for m, sign in [(12105420, -1), (12105421, 1)]:
        x = F(m, 10**7)
        u = 10*(x-F(23, 20)-F(9, 400)/(x-F(13, 20)))
        assert 0 < u < F(1, 3) and sign*(u*(10*x-7-u)-1) > 0
    x = state(10)[0].mid()
    r = 2/(10*x-7+sqrt((10*x-7)**2-4))
    print('asymptotic fee ratio per extra link (approx)', 1/r**2, -2*log(r))


if __name__ == '__main__':
    main()
