"""Outward-rounded finite certificate for SHEAR_RELAY.md. Standard library only."""
from functools import cache
from itertools import product
from math import factorial, isqrt
from fractions import Fraction

S = 10**26


class I:
    """Interval with endpoints in units of 1/S. Division requires positive divisor."""
    def __init__(self, a, b=None):
        self.lo, self.hi = (a*S, a*S) if b is None else (a, b)
        assert type(self.lo) is type(self.hi) is int and self.lo <= self.hi

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, y):
        y = box(y)
        return I(self.lo+y.lo, self.hi+y.hi)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        y = box(y)
        p = [a*b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return I(min(p)//S, -(-max(p)//S))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = box(y)
        assert y.lo > 0
        return I(self.lo*S//(y.hi if self.lo >= 0 else y.lo),
                 -((-self.hi*S)//(y.lo if self.hi >= 0 else y.hi)))

    def __pow__(self, n):
        assert n >= 0
        if n == 0:
            return I(1)
        h = self**(n//2)
        return h*h if n % 2 == 0 else h*h*self


def box(x):
    return x if isinstance(x, I) else I(x)


ulp = I(-1, 1)


def atan_inv(m):
    assert m**53 > S
    return sum(I((-1)**k)/((2*k+1)*m**(2*k+1)) for k in range(26)) + ulp


def small_exp(x):
    assert -S//100 <= x.lo <= x.hi <= S//100
    assert 2*S < 100**15*factorial(15)
    return sum(x**k/factorial(k) for k in range(15)) + ulp


pi = 16*atan_inv(5) - 4*atan_inv(239)
E = small_exp(I(-1)/128)**256
n = 20_000
delta = I(1)/n**4
B = E/(8*pi**2*n**2)
beta = I(9)/500
root = isqrt(3*S*S)
s3 = I(root, root+1)
forms = list(product(range(13), repeat=2))
winners = [(1, 10), (10, 1)]


def sign(k):
    return 0 if k == 0 else (1 if k <= 6 else -1)


def charge(f):
    return sum(map(sign, f))


def contacts(m):
    # m is the sign of the offset. Angles are multiples of pi/3.
    L = n + I(m)/4
    dots = [I(m), (m+s3)/2, (-m+s3)/2]
    vals = [small_exp(-v/(4*pi*L))/16 for v in dots+[-x for x in dots]]
    return [I(0)] + vals + [-x for x in vals]


samples = [contacts(m) for m in (-1, 1)]
commands = {f: tuple(v[f[0]]+v[f[1]] for v in samples) for f in forms}


@cache
def work(lo, hi):
    # Inviscid second return relative to the ideal load, in work units.
    D = I(lo, hi)
    assert D.lo >= S*n//2
    j = (lo+hi+S)//(2*S)
    x = 2*pi*(D-j)
    assert -4*S <= x.lo <= x.hi <= 4*S
    assert 4**50*S < factorial(50)
    c = I(1)
    for k in range(24, 0, -1):
        c = 1-x*x*c/((2*k)*(2*k-1))
    t = (1-(c+ulp))/(8*pi**2*D**2)
    assert -S//10**8 <= t.lo <= t.hi <= S//10**8
    assert 2*S < 10**40
    return -E*(sum(t**k/(factorial(k)**2) for k in range(1, 5))+ulp)


def shared(f, g):
    y = I(0)
    for m, d, e in zip((-1, 1), commands[f], commands[g]):
        D = (n+I(m)/4)*(1+(d+e)/2)
        y += work(D.lo, D.hi)
    return y/2 + I(-31*S, 31*S)*delta


def charge_cost(f):
    return beta*sum(d*d for d in commands[f])/2 + I(-1*S, S)*delta


def check():
    good = [f for f in forms if charge(f) == 0]
    bad = [f for f in forms if charge(f) != 0]
    assert (len(good), len(bad)) == (73, 96)
    y = {(f, g): shared(f, g) for f in forms for g in forms}
    cost = {f: charge_cost(f) for f in forms}
    spread = max(v.hi for v in y.values())-min(v.lo for v in y.values())
    benefit = min(y[w,g].lo-y[f,g].hi for w in winners for g in good
                  for f in good if f not in winners)
    expense = max(cost[w].hi for w in winners)
    gap = (min(y[f,g].lo-cost[f].hi for f in good for g in forms)
           - max(y[f,g].hi-cost[f].lo for f in bad for g in forms))
    assert spread <= 10*B.lo and benefit*10000 >= 29*B.hi
    assert expense*10000 <= 12*B.lo and gap*100000 >= S
    print(len(y), 'ordered encounters. Rounded diagnostics only')
    print('spread/B <= %.8g, benefit/B >= %.8g, cost/B <= %.8g, gap >= %.8g' %
          (spread/B.lo, benefit/B.hi, expense/B.lo, gap/S))
    M = 10**19
    b = alpha = Fraction(1, 100000)
    s = Fraction(B.lo, S*1000)
    eta = s/64
    assert M % 400000 == 0 and 0 < eta <= min(s/32, b*alpha/32, Fraction(1, 8))
    D = eta**2/(21632*M)
    H = 1 + (8*M)//D
    # exp(-x) <= 2^-floor(x). No large exponents needed.
    assert 4*H < 2**300 and b/8*(alpha*M/4-1) >= 300
    assert 2*(104*M/(eta*alpha)+H) < 10**76
    assert 200*10**200 < 2**700
    assert min(b/8*(alpha*M/2-1), s/8*(M//4-1)) >= 700
    assert b*(M-1) > 9*10**13
    print('Mean acquisition < 10^76 births. Persistence > 99% over 10^200 births.')


if __name__ == '__main__':
    check()
