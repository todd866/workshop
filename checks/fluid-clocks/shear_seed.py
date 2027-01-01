"""Finite checks for SHEAR_SEED.md. Python 3.11+, no dependencies."""
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
from functools import cache

getcontext().prec = 70
A, B = F(1811, 6144), F(65, 48)


def dec(x):
    return D(x.numerator) / D(x.denominator)


def h(x):
    return 2*x/(1+x*x)


def cost(x):
    return x*x/(2*(1+x*x))


@cache
def w(x, y):
    a, b = h(x), h(y)
    q = ((a+b)/2)**2
    return q*(B-q-A*(a*a+b*b)/2)


def potential(n, x):
    return (n-2)*w(x, x)/2 - (n-1)*cost(x)


def gap(n, i, x, y):
    # Directly average each focal type over its other n-1 partners.
    py = ((i-1)*w(y, y)+(n-i)*w(y, x))/(n-1) - cost(y)
    px = (i*w(x, y)+(n-i-1)*w(x, x))/(n-1) - cost(x)
    return py-px


def fixation(n, x, y, strength):
    first, last = gap(n, 1, x, y), gap(n, n-1, x, y)
    assert (first+last)*(n-1)/2 == potential(n, y)-potential(n, x)
    if n >= 12 and 0 <= x < y <= F(1, 3):
        assert min(first, last) >= (y-x)**2/16
    steps = [F(0)]
    for i in range(1, n):
        steps.append(steps[-1] + gap(n, i, x, y))
    assert steps[-1] == potential(n, y)-potential(n, x)
    return 1/sum((-strength*dec(d)).exp() for d in steps)


def close(a, b):
    assert abs(a-b) < D('1e-48')*max(abs(a), abs(b), D('1e-60')), (a, b)


def solve(lo, hi, start, left, right):
    # Independent tridiagonal solve, with absorbing endpoints.
    upper, rhs = {}, {}
    for j in range(lo+1, hi):
        diag = left[j]+right[j]+left[j]*upper.get(j-1, 0)
        upper[j] = -right[j]/diag
        rhs[j] = (1+left[j]*rhs.get(j-1, 0))/diag
    value = D(0)
    for j in range(hi-1, start-1, -1):
        value = rhs[j]-upper[j]*value
    return value


def run(n, K, strength=1):
    assert K % 12 == 0 and n >= 2
    a, b, c = K//4, K//3, K//2
    x = {j: F(j, K) for j in range(-K, K+1)}
    v = {j: potential(n, t) for j, t in x.items()}
    weights = {j: (strength*dec(z)).exp() for j, z in v.items()}
    left, right = {}, {}
    for j in range(-K, K):
        right[j] = fixation(n, x[j], x[j+1], strength)/2
        left[j+1] = fixation(n, x[j+1], x[j], strength)/2
        close(weights[j]*right[j], weights[j+1]*left[j+1])
        assert v[j] == v[-j] and w(x[j], -x[j]) == 0
    if n == 2:
        assert max(v, key=v.get) == 0
    if n >= 12:
        assert v[b]-max(v[a], v[c]) >= F(n, 100)
        assert all(v[j+1] > v[j] for j in range(b))
        assert all(w(x[i], x[j]) - cost(x[i]) >= F(1, 100)
                   for i in range(a, c+1) for j in range(a, c+1))
    discover = solve(-b, b, 0, left, right)
    flux = sum(sum(weights[i] for i in range(-j, j+1))
               / (2*weights[j]*right[j]) for j in range(b))
    close(discover, flux)
    exit_time = solve(a, c, b, left, right)
    if strength == 0:
        close(discover, D(n*b*b))
        close(exit_time, D(n*(b-a)*(c-b)))
    if n >= 12:
        assert discover <= D(n*b*b)+D('1e-40')
        if strength:
            assert discover <= D(b*b)/(1-(-D(strength)/(16*K*K)).exp())
            # Every exit must first hit a boundary. Sum tail probabilities.
            scale = (strength*dec(v[b]-max(v[a], v[c]))).exp()
            assert exit_time >= scale/4
    print(f"{n:4d} {K:3d} {strength:3d} {discover:12.4f} {exit_time:14.6E}")


def check():
    # For a nonconstant reversible kernel, entrance flux matters.
    left = {-1: D('.4'), 0: D('.25'), 1: D('.1')}
    right = {-j: p for j, p in left.items()}
    close(solve(-2, 2, 0, left, right), D(5))
    # Reflecting one-step scattering is a permutation on site and direction.
    for K in (12, 24, 48):
        domain = {(j, d) for j in range(-K, K+1) for d in (-1, 1)}
        image = {(j+d, d) if abs(j+d) <= K else (j, -d) for j, d in domain}
        assert image == domain
    print("   n   K   s     discover      band exit")
    for n in (2, 12, 48, 96, 192, 384, 768):
        run(n, 12)
    for K in (12, 24, 48):
        run(48, K, 0)
        run(48, K, 2)


if __name__ == "__main__":
    check()
