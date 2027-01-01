"""Rational enclosures for two changes of optimum. Python 3.10+, assertions on."""
from fractions import Fraction as Q
from math import isqrt

def root(x):
    scale = 10**30
    p = isqrt(x.numerator*scale**2//x.denominator)
    lo, hi = Q(p, scale), Q(p+1, scale)
    assert 0 < lo <= hi and lo**2 <= x < hi**2
    return lo, hi


def low_order(r):
    y = Q(1, 20)+Q(8, 5*r)
    return 400-8*y


def team(r, time):
    # t is the trial time. Each active site contributes
    # 5*((1+k)*t*tau - (k+1/2)*tau^2 - t^2/2).
    lo, hi = Q(0), Q(0)
    for t2 in [low_order(r)]*r + [Q(1998, 5)]*(4-r):
        l, h = root(t2)
        if time <= l:
            continue
        assert h < time < 21*l/20
        c = 5*(Q(11, 20)*t2+time*time/2)
        lo += Q(21, 4)*time*l-c
        hi += Q(21, 4)*time*h-c
    return lo, hi


def certify(i, j, left, right, lower, upper):
    lo, hi = Q(left), Q(right)
    assert root(low_order(4))[1] < lo < hi < root(Q(1998, 5))[0]
    assert team(i, lo)[0] > team(j, lo)[1]
    assert team(i, hi)[1] < team(j, hi)[0]
    wlo, whi = 2*team(i, lo)[0], 2*team(i, hi)[1]
    assert Q(lower) < wlo < whi < Q(upper)
    print(i, j, "time in", left, right, "capacity in", lower, upper)


def squarefree(n):
    p = 2
    while p*p <= n:
        while n % (p*p) == 0:
            n //= p*p
        p += 1
    return n


if __name__ == "__main__":
    assert Q(101, 5) < Q(22, 21)*root(low_order(2))[0]
    assert team(4, Q(101, 5))[0] > Q(35, 8)
    certify(2, 3, "19.9809478239", "19.9809478240", "2.77757738", "2.77757739")
    certify(3, 4, "19.9854797132", "19.9854797133", "2.89911270", "2.89911272")
    classes = [squarefree(10*x) for j in range(1, 5) for x in (90-j, 10+j)]
    assert len(set(classes)) == 8
    print("Distinct square-free parts", classes)
