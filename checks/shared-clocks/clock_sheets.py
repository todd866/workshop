"""Rational window certificate and independent jet checks for CLOCK_SHEETS.md."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import factorial, sqrt

ORDER = 48
STEP = F(1, 10)


def add(v, key, value):
    if value:
        v[key] += value


def column(sine):
    """WDW y'' = -(A+h B)y in the basis sqrt((2i)!(2j)!) |2i,2j>."""
    unit = {(0, 0): F(1)}
    cols = [{}, unit] if sine else [unit, {}]
    h = [F(0)]+[F(2**(m-1), factorial(m)) for m in range(1, ORDER)]
    for k in range(ORDER-1):
        nxt = defaultdict(F)
        for a, v in cols[k].items():
            add(nxt, a, -(4*sum(a)+2)*v)
        tmp = defaultdict(F)
        for j in range(1, k+1):
            for a, v in cols[k-j].items():
                add(tmp, a, h[j]*v)
        for (i, j), v in tmp.items():
            add(nxt, (i, j), -(4*(i+j)+2)*v)
            add(nxt, (i+1, j), -v)
            add(nxt, (i, j+1), -v)
            if i:
                add(nxt, (i-1, j), -2*i*(2*i-1)*v)
            if j:
                add(nxt, (i, j-1), -2*j*(2*j-1)*v)
        cols.append({a: v/((k+1)*(k+2)) for a, v in nxt.items() if v})
    for k, col in enumerate(cols):
        assert all(3*sum(a) <= k for a in col)
        assert all(col[j, i] == v for (i, j), v in col.items())
        assert sum(factorial(2*i)*factorial(2*j)*v*v
                   for (i, j), v in col.items()) <= 9**k
    if not sine:
        assert cols[3][1, 0] == -F(1, 6)
        assert cols[6][1, 1] == F(1, 90)
    return cols


def mass(cols, a):
    # Uniform integral on [-STEP, STEP] divided by 2*STEP.
    terms = [(j, col[a]*STEP**j) for j, col in enumerate(cols) if a in col]
    norm2 = factorial(2*a[0])*factorial(2*a[1])
    return norm2 * sum(u*v/(1+i+j) for i, u in terms for j, v in terms
                       if (i+j) % 2 == 0)


def certify():
    c, s = column(False), column(True)
    z = 3*STEP
    tail = z**(ORDER+1)/(1-z)
    err = 2*tail/(1-z)
    assert err < F(1, 10**24)
    print("Exact degree", ORDER, "uniform half-width", STEP)
    print(f"Full-space amplitude tail <= {float(tail):.6g}, entry error < 1e-24")
    for name, weight in (("standing", 0), ("one orientation or incoherent mixture", 2)):
        u, v, w = [mass(c, a)+weight*mass(s, a)
                   for a in ((0, 0), (1, 0), (1, 1))]
        print(f"{name}: P00={float(u):.10g}  C={float(v):.10g}  P22={float(w):.10g}")
        lo, hi = v-err, (u+err)*(w+err)
        assert lo > 0 and lo**2 > hi
        assert lo**2/hi > F(163, 100)
        print(f"  C^2/(P00 P22) lower bound {float(lo**2/hi):.9f} (rounded)")
    gramcheck(c, s, err)


def gramcheck(c, s, err):
    cs = []
    for vc, vs in zip(c, s):
        tot = defaultdict(F, vc)
        for a, v in vs.items():
            tot[a] += v
        cs.append(tot)
    def gram(a):
        u, v, uv = mass(c, a), mass(s, a), mass(cs, a)
        return u, (uv-u-v)/2, v

    g, z, p = (gram(a) for a in ((0, 0), (1, 0), (1, 1)))
    t, l = F(6, 10**9), 250000000
    a, b, d = [10**12*(2*v-t*u-l*w) for u, v, w in zip(g, z, p)]
    assert a >= 201 and abs(b) <= F(9, 10) and d >= F(26, 100)
    e = 10**12*(2+t+l)*err
    assert e < F(1, 1000)
    assert (a-e)*(d-e) > (abs(b)+e)**2
    print(f"Scaled Gram polynomial entries {float(a):.8g}, {float(b):.8g}, {float(d):.8g}")
    print("All coherent slopes and mixtures: ratio > 3/2 when defined")


def derivative_check(weights, odd):
    # Orthonormal basis, differentiating the original equation at the reference.
    from math import comb
    n = len(weights)
    zero = (0,)*n
    ket = {zero: 1.}
    jets = [{}, ket] if odd else [ket, {}]
    for k in range(6):
        out = defaultdict(float)
        for j in range(k+1):
            mult = comb(k, j)*(2**(j-1) if j else 1.)
            for a, v in jets[k-j].items():
                e = sum(w*(4*h+1) for h, w in zip(a, weights))
                out[a] -= mult*v*e
                if j:
                    for i, w in enumerate(weights):
                        for step in (1, -1):
                            if a[i]+step < 0:
                                continue
                            h = 2*max(a[i], a[i]+step)
                            b = a[:i]+(a[i]+step,)+a[i+1:]
                            out[b] -= mult*w*v*sqrt(h*(h-1))
        jets.append(out)

    def test(coords, order, coeff):
        state = tuple(int(i in coords) for i in range(n))
        assert all(col.get(state, 0) == 0 for col in jets[:order])
        assert abs(jets[order][state]/factorial(order)-coeff) < 1e-12

    for i in range(n):
        test((i,), 3+odd, -sqrt(2)*weights[i]/(12 if odd else 6))
    for i, j in combinations(range(n), 2):
        test((i, j), 6+odd, 2*weights[i]*weights[j]/(252 if odd else 90))
    return n*(n-1)//2


if __name__ == "__main__":
    total = sum(derivative_check([1.+0.15*j for j in range(n)], odd)
                for n in range(2, 9) for odd in (False, True))
    print(f"Orthonormal derivatives: {total} pair checks for 2..8 species")
    certify()
