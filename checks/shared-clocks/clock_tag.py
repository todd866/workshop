"""Three-field signed-current certificate. Exact Q(sqrt(2)) arithmetic."""
from fractions import Fraction as F
from math import factorial
from itertools import product

ZERO = (F(0), F(0))
ONE = (F(1), F(0))
ROOT = (F(0), F(1))
NU = (ONE, ROOT, (F(1), F(1)))
N = 24
S = F(1, 100)


def plus(x, y):
    return x[0]+y[0], x[1]+y[1]


def times(x, y):
    return x[0]*y[0]+2*x[1]*y[1], x[0]*y[1]+x[1]*y[0]


def scale(q, x):
    return q*x[0], q*x[1]


def negative(x):
    a, b = x
    if b == 0:
        return a < 0
    if b < 0:
        return a < 0 or a*a < 2*b*b
    return a < 0 and a*a > 2*b*b


def put(v, a, x):
    v[a] = plus(v.get(a, ZERO), x)


def series():
    # Sparse Taylor coefficients, each coordinate is half a number eigenvalue.
    y = [{(0, 0, 0): ONE}, {}]
    h = [F(0)]+[F(2**(m-1), factorial(m)) for m in range(1, N)]
    for k in range(N-1):
        tmp, out = {}, {}
        for j in range(1, k+1):
            for key, amp in y[k-j].items():
                put(tmp, key, scale(h[j], amp))
        for key in y[k].keys() | tmp.keys():
            v = tmp.get(key, ZERO)
            w = plus(y[k].get(key, ZERO), v)
            for i, (p, mass) in enumerate(zip(key, NU)):
                put(out, key, scale(-(4*p+1), times(mass, w)))
                if v == ZERO:
                    continue
                put(out, key[:i]+(p+1,)+key[i+1:], scale(-1, times(mass, v)))
                if p:
                    put(out, key[:i]+(p-1,)+key[i+1:], scale(-2*p*(2*p-1), times(mass, v)))
        y.append({a: scale(F(1, (k+1)*(k+2)), v) for a, v in out.items() if v != ZERO})
        assert all(3*sum(a) <= k+2 for a in y[-1])
    return y


def certificate():
    y = series()
    # The two amplitudes have basis factors sqrt(2) and 2.
    f = [col.get((0, 0, 1), ZERO) for col in y]
    g = [col.get((1, 1, 0), ZERO) for col in y]
    assert f[3] == scale(F(-1, 6), NU[2])
    assert g[6] == scale(F(1, 90), ROOT)
    w = [ZERO]*(2*N)
    for i, u in enumerate(f):
        for j, v in enumerate(g):
            if i+j:
                k = i+j-1
                w[k] = plus(w[k], scale(2*(j-i), times(ROOT, times(u, v))))
    assert w[:8] == [ZERO]*8
    assert w[8] == scale(F(-1, 45), NU[2])
    avg = ZERO
    for k in range(0, 2*N, 2):
        avg = plus(avg, scale(S**k/(k+1), w[k]))
    assert negative(plus(avg, (F(5, 10**19), F(0))))
    assert negative(plus(scale(-1, avg), (F(-7, 10**19), F(0))))
    tail = F(1, 20)**(N+1)/(1-F(1, 20))
    vel = 5*(N+1)*F(1, 20)**N/(1-F(1, 20))**2
    assert 2*(6*tail+2*vel) <= F(1, 10**26)
    print(f"F polynomial degree {N}, mean current polynomial {float(avg[0])+2**.5*float(avg[1]):.10g}")
    print("Full mean current lies between -7.1e-19 and -4.9e-19")
    print("Analytic truncation allowance <= 1e-26")


def resonances():
    count = 0
    for i, j, k in product(range(-10, 11), repeat=3):
        total = plus(plus(scale(i, NU[0]), scale(j, NU[1])), scale(k, NU[2]))
        if total == ZERO and (i, j, k) != (0, 0, 0):
            assert i == j == -k and i*j*k != 0
            count += 1
    assert count == 20
    print("9261 integer shifts, 20 nonzero resonances, all require every field")


if __name__ == "__main__":
    resonances()
    certificate()
