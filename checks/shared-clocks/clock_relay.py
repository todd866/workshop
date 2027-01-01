"""CLOCK_RELAY.md. Standard library only. No matrix reduction in the Gibbs check."""
from decimal import Decimal, getcontext
from fractions import Fraction
from itertools import product
from math import comb, factorial, sqrt

getcontext().prec = 52
D = Decimal


def matmul(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def thermal(p, q, det, g=D(4), gap=D(10)):
    """Full three-spin Gibbs state in endpoint, relay, endpoint order."""
    energies = [gap*(p-1), det, gap*(q-1)]
    h = [[D(0)]*8 for _ in range(8)]
    for i in range(8):
        h[i][i] = sum(x for bit, x in zip([4, 2, 1], energies) if bit & i)
        for bit, amp in ((4, g*p), (1, g*q)):
            if bool(i & bit) != bool(i & 2):
                h[i][i ^ bit ^ 2] = -amp
    eye = [[D(int(i == k)) for i in range(8)] for k in range(8)]
    x = eye
    for j in range(32, 0, -1):
        x = [[y-z/(128*j) for y, z in zip(row, col)]
             for row, col in zip(eye, matmul(h, x))]
    for _ in range(7):
        x = matmul(x, x)
    total = sum(x[i][i] for i in range(8))
    states = [0, 1, 4, 5]
    rho = [[(x[i][j]+x[i+2][j+2])/total for j in states] for i in states]
    assert all(abs(rho[i][j]-rho[j][i]) < D("1e-45")
               for i in range(4) for j in range(4))
    assert all(rho[i][j] == 0 for i in range(4) for j in range(4)
               if i != j and {i, j} != {1, 2})
    return total, rho


def info(rho):
    a, u, v, b = [rho[i][i] for i in range(4)]
    z = rho[1][2]
    r = ((u-v)**2+4*z*z).sqrt()
    def ent(*ps):
        return -sum(x*x.ln() for x in ps)
    h = ent(a, b, (u+v+r)/2, (u+v-r)/2)
    return ent(a+u, b+v)+ent(a+v, b+u)-h, ent(a, u, v, b)-h


def limiting(det):
    d = det/2
    def ch(x):
        return (x.exp()+(-x).exp())/2
    def f(y):
        return ch(d)+ch((d*d+y).sqrt())
    return f(16)**2/(f(0)*f(32))


def check_thermal():
    print("D   lapse      wiring ratio   2z/lapse      I(F:S)/lapse^2     dephasing loss/lapse^2")
    rows = 0
    for det in map(D, [0, 4, 8, 16]):
        hh = thermal(D(1), D(1), det)[0]
        ref = limiting(det)
        slow = []
        for s in ("0", "0.001", "0.01", "0.05", "0.2", "0.4", "0.8", "0.9", "1"):
            p = D(s)
            mixed, rho = thermal(D(1), p, det)
            same = thermal(p, p, det)[0]
            ratio = mixed*mixed/(hh*same)
            bound = (16*p*p).exp()
            assert ref/bound-D("1e-43") <= ratio <= ref*bound+D("1e-43")
            if p <= D(".05") and det in (0, 16):
                assert (ratio > 1) if det == 0 else (ratio < 1)
            if p == 1:
                assert abs(ratio-1) < D("1e-43")
            if p == 0:
                assert rho[1][2] == 0
                print(f"{int(det):2}  {s:7}   {ratio:.9f}  (limiting ratio)")
                continue
            mi, loss = info(rho)
            c = 2*rho[1][2]
            assert 16*p*(-det).exp()/mixed <= c <= 4*p
            assert 0 < c*c/2 <= loss <= mi <= 8*p*p
            if p < D(".05"):
                slow.append(mi/p**2)
            print(f"{int(det):2}  {s:7}   {ratio:.9f}   {c/p:.9f}   {mi/p**2:.11f}       {loss/p**2:.11f}")
            rows += 1
        assert abs(slow[0]/slow[1]-1) < D(".1")
    return rows


def checked_block(m, z):
    """Exact product-state entries. Direct trace and squared overlap sums."""
    a, u, v, b = [Fraction(x, 10) for x in [1, 2, 3, 4]]
    diag = [a, u, v, b]
    w = z*z
    assert w < u*v
    def moves(x):
        # Operator sum over all ordered distinct copies.
        for i, first in enumerate(x):
            if first != 1:
                continue
            for j, second in enumerate(x):
                if second == 2:
                    y = list(x)
                    y[i], y[j] = 2, 1
                    yield tuple(y)
    states = list(product(range(4), repeat=m))
    first = second = chi = Fraction(0)
    for x in states:
        # Enumerate nonzero entries in row x, keeping exactly equal total energies.
        row = {}
        for y in product(*[(1, 2) if i in (1, 2) else (i,) for i in x]):
            if x.count(1) == y.count(1):
                t = Fraction(1)
                for i, j in zip(x, y):
                    t *= z if i != j else diag[i]
                row[y] = t
        chi += sum(val*val for val in row.values())/row[x]
        for y in moves(x):
            first += row[y]
            for t in moves(y):
                second += row[t]
    edges = m*(m-1)
    assert first == edges*w
    assert second == edges*((m-2)*(m-3)*w*w+(m-2)*(u+v)*w+u*v)
    assert chi == sum(comb(m,k)*comb(m-k,k)*(w*w/(u*v))**k
                      for k in range(m//2+1))
    assert chi <= sum((edges*w*w/(u*v))**k/factorial(k)
                      for k in range(m//2+1))
    return first, second-first*first, chi


def check_blocks():
    results = {}
    total = 0
    for z in (Fraction(0), Fraction(1, 50), Fraction(1, 10), Fraction(1, 5)):
        for m in range(1, 6):
            results[m] = checked_block(m, z)
        for k in range(1, 5):
            for sizes in product(range(1, 6), repeat=k):
                pairs = sum(m*(m-1) for m in sizes)
                mean = sum(results[m][0] for m in sizes)
                var = sum(results[m][1] for m in sizes)
                assert mean == pairs*z*z
                excess = max(Fraction(0), var - Fraction(pairs, 4))
                assert excess**2 <= pairs**3*z**4
                total += 1
    return total


def check_kerr():
    total = 0
    for spin in (0., .9, .99999, 1.):
        h = sqrt(1-spin**2)
        for p in (0.4, 0.05, 0.005, 0.0005):
            r = (1+sqrt(1-(1-p*p)**2*spin**2))/(1-p*p)
            k = (r-1-h)*(r-1+h)/(r*r+spin**2)
            assert r > 1+h and abs(k/p**2-1) < 1e-8
            total += 1
    return total


if __name__ == "__main__":
    num = check_thermal()
    print(f"{num} positive-lapse thermal comparisons and 4 decoupled controls passed.")
    print(f"20 exact single blocks and {check_blocks()} exact block assemblies passed.")
    print(f"{check_kerr()} Kerr axial lapse substitutions passed.")
