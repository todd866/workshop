"""Exact comparisons over Q(phi), with phi^2=phi+1. Python 3.10+."""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import sqrt


class Pair:
    """a + b phi. All order checks reduce to signed rational comparisons."""
    def __init__(self, a, b=0):
        self.a, self.b = Q(a), Q(b)

    def __add__(self, other):
        t = as_pair(other)
        return Pair(self.a+t.a, self.b+t.b)

    __radd__ = __add__

    def __neg__(self):
        return Pair(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        t = as_pair(other)
        return Pair(self.a*t.a+self.b*t.b, self.a*t.b+self.b*(t.a+t.b))

    __rmul__ = __mul__

    def inverse(self):
        d = self.a**2+self.a*self.b-self.b**2
        return Pair((self.a+self.b)/d, -self.b/d)

    def __truediv__(self, other):
        return self * as_pair(other).inverse()

    def __rtruediv__(self, other):
        return self.inverse()*other

    def __eq__(self, other):
        t = as_pair(other)
        return self.a == t.a and self.b == t.b

    def __lt__(self, other):
        d = self-other
        x, y = 2*d.a+d.b, d.b
        if y == 0:
            return x < 0
        if y > 0:
            return x < 0 and x*x > 5*y*y
        return x <= 0 or x*x < 5*y*y

    def __gt__(self, other):
        return as_pair(other) < self

    def approx(self):
        return float(self.a)+float(self.b)*(1+sqrt(5))/2


def as_pair(z):
    return z if isinstance(z, Pair) else Pair(z)


PHI = Pair(0, 1)


@cache
def result(low, high, clamped=0):
    m = low+high
    G = low*Q(1, 2)+high*(1+PHI/2)
    assert 0 <= clamped <= m and m > 0
    if m < G:
        v = (m+clamped)/(G+clamped)
        x = 1-v
        assert 0 < x and G*v == (m-clamped) + clamped*(2-v)
        expected = clamped*x*x
    else:
        v = 2*m/(m+G)
        x = Pair(0)
        assert not v < 1 and G*v == m*(2-v)
        expected = m*(1-v)*(1-v)
    missing = m - G*v*v - (m-clamped)*x
    assert missing == expected
    return missing


@cache
def improve(a, b, c, d):
    gain = result(a, b)+result(c, d)-result(a+c, b+d)
    assert not gain < 0
    if (0 < result(a, b) or 0 < result(c, d)) and a*d != b*c:
        assert not gain < Q(1, 16*(a+b+c+d)**3)
        return True
    assert gain == 0
    return False


def blocks(n, low, links):
    start = 0
    for i in range(n):
        if not links & (1 << i):
            k = sum(j in low for j in range(start, i+1))
            yield k, i+1-start-k
            start = i+1


def routes(p, q):
    n = p+q
    checked = 0
    for low in combinations(range(n), p):
        for links in range(1 << (n-1)):
            parts = list(blocks(n, low, links))
            choices = [improve(*a, *b) for a, b in zip(parts, parts[1:])]
            assert any(choices) == (len(parts) > 1)
            checked += 1
    return checked


def large(p, q):
    n = p+q
    assert p*p-p*q-q*q == -1
    assert 0 < q*(PHI*q-p) < 1
    assert result(p, q) == 0
    for a in range(p+1):
        for b in range(q+1):
            if 0 < a+b < n:
                assert 0 < result(a, b) + result(p-a, q-b)
    for c in range(1, n+1):
        assert 0 < result(p, q, c)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert PHI*PHI == PHI+1 and PHI*(PHI-1) == 1
    p, q = 1, 1
    paths = splits = 0
    for _ in range(5):
        large(p, q)
        splits += (p+1)*(q+1)-2
        if p+q <= 13:
            paths += routes(p, q)
        p, q = 2*p+q, p+q
    print("proper subcounts", splits, "path configurations", paths,
          "distinct neighbour tests", improve.cache_info().currsize)
    # One surplus type can support several independent, well-supplied groups.
    assert result(1, 1) == result(2, 2) == 0 and not improve(1, 1, 1, 1)
    n, fee = 5, Q(1, 32*5**3)
    assert result(3, 0) == Q(1, 3)
    for label, loss, links in (("independent", result(3, 0)+result(0, 2), 0),
                               ("rigid", result(3, 2, n), 4),
                               ("shared", result(3, 2), 4)):
        print(label, round((n-loss-fee*links).approx(), 9))


if __name__ == "__main__":
    main()
