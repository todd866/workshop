"""Local wiring, neutral passage and two-founder contests for SHEAR_PAIR.md."""
from math import cos, sin, pi, exp, fsum, isclose, expm1
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product

SITES = list(range(-1, 6))
STATES = list(product(SITES, repeat=2))
EMPTY = (-1, -1)
WIN = (0, 3)


def neighbours(state):
    out = []
    for side, (i, j) in enumerate((state, state[::-1])):
        opts = (range(6) if j == -1 else (j,)) if i == -1 else (
            [(i-1) % 6, (i+1) % 6] + ([-1] if j in (i, -1) else []))
        out += [(j, a) if side else (a, j) for a in opts]
    return out


def distance(q):
    i, j = q
    if -1 in q:
        return 5 if q == EMPTY else 4
    return min(i, 6-i)+abs(j-3)


def solve(edges):
    # Each edge value is twelve times the per-proposal transition weight.
    order = [q for q in STATES if q != WIN]
    mat = []
    for q in order:
        row = [-edges[q].get(k, 0) for k in order]
        row[order.index(q)] = sum(edges[q].values())
        mat.append(row+[12])
    for i, row in enumerate(mat):
        h = row[i]
        assert h > 0
        row[:] = [x/h for x in row]
        for j, other in enumerate(mat):
            if i == j or not other[i]:
                continue
            a = other[i]
            other[:] = [x-a*y for x, y in zip(other, row)]
    return {WIN: 0, **dict(zip(order, (r[-1] for r in mat)))}


def neutral():
    edges = {q: {k: F(1) for k in neighbours(q)} for q in STATES}
    t = solve(edges)
    for q, row in edges.items():
        assert len(row) == len(neighbours(q)) <= 12
        assert all(q in edges[k] for k in row)
        if q != WIN:
            assert sum(t[q]-t[k] for k in row) == 12
    return t

A = 1/16
C = 0.266
ANGLES = (-pi/2, -pi/4, pi/4, pi/2)
MU = fsum(sin(x)**2 for x in ANGLES)/len(ANGLES)


def table(tilt, n=None):
    # n=None uses the limiting work. Finite n here tests zero diffusion.
    z = [tilt+j*pi/3 for j in range(6)]

    def signal(q, x):
        i, j = q
        if -1 in q:
            return 0.
        def harmonic(a):
            return sin(a)-sin(a-x)
        if n is None:
            return A*(harmonic(z[i])-harmonic(z[j]))/2
        L = n + x/(2*pi)
        gamma = .5
        r = [expm1(-gamma*harmonic(a)/(2*pi*L)) for a in (z[i], z[j])]
        return -A*pi*L*(r[0]-r[1])/gamma

    def energy(x):
        if n is None:
            return cos(x)-1
        # Negative terminal excess energy in units exp(-2)*gamma^2/(2*pi^2*n^2).
        L = n + x/(2*pi)
        gamma = .5
        t = (gamma*sin(x/2)/(pi*L))**2
        s = 1.
        for k in range(9, 0, -1):
            s = 1+t*s/(k*k)
        # Re-evaluate without cancellation of the constant term.
        u = t
        terms = [t]
        for k in range(2, 10):
            u *= t/(k*k)
            terms.append(u)
        assert isclose(1+fsum(terms), s, rel_tol=1e-14)
        return -fsum(terms)*2*pi*pi*n*n/gamma**2

    values = {(q, x): signal(q, x) for q in STATES for x in ANGLES}

    def work(q, k):
        return fsum(energy(x-(values[q, x]+values[k, x])/2)-energy(x)
                    for x in ANGLES)/(len(ANGLES)*MU)

    def cost(q):
        return C*fsum((values[q, x]/(1 if n is None else 1+x/(2*pi*n)))**2
                      for x in ANGLES)/(len(ANGLES)*MU)

    pairs = [(q, k) for q in STATES for k in neighbours(q)+[q]]
    pairs.append((EMPTY, WIN))
    return {p: work(*p) for p in pairs}, {q: cost(q) for q in STATES}


def contest(data, M, R, fee):
    W, cost = data
    s = R/M
    price = {q: cost[q]+fee*(2-q.count(-1)) for q in STATES}
    V = {q: (M-2)*W[q, q]/2-(M-1)*price[q] for q in STATES}

    def delta(q, k, i):
        return (((i-1)*W[k, k]+(M-2*i)*W[q, k]-(M-i-1)*W[q, q])/(M-1)
                - (price[k]-price[q]))

    def fixation(q, k):
        sums = [0.]
        for i in range(1, M):
            d = delta(q, k, i)
            if -1 not in q+k and distance(k) < distance(q):
                assert d >= .001
            sums.append(sums[-1]+d)
        assert isclose(sums[-1], V[k]-V[q], abs_tol=1e-10)
        return 1/fsum(exp(-s*u) for u in sums)

    assert min(delta(EMPTY, WIN, i) for i in range(1, M)) > .001
    assert min(V[WIN]-V[k] for k in STATES if k != WIN) >= M/1100
    edges = {q: {k: fixation(q, k) for k in neighbours(q)} for q in STATES}
    weights = {k: exp(s*(V[k]-V[WIN])) for k in STATES}
    for q in STATES:
        for k in edges[q]:
            assert isclose(weights[q]*edges[q][k], weights[k]*edges[k][q], rel_tol=1e-9)
    hit = solve(edges)[EMPTY]
    if R == 0:
        assert isclose(hit, 10932*M/47, rel_tol=1e-10)
    if fee == 0:
        assert hit <= 10932*M/47+1e-6
    r = edges[EMPTY][0, -1]
    assert hit >= (13+exp(s*fee*(M-1)))/r
    if M == 120 and R >= 500 and fee > 0:
        with localcontext() as ctx:
            ctx.prec = 60
            high = {q: {k: Decimal.from_float(v) for k, v in row.items()}
                    for q, row in edges.items()}
            precise = float(solve(high)[EMPTY])
        assert isclose(precise, hit, rel_tol=1e-4)
        hit = precise
    return hit, 1/fsum(weights.values())


def main():
    t = neutral()
    assert t[EMPTY] == max(t.values()) == F(10932, 47)
    assert sum(len(neighbours(q)) for q in STATES) == 216
    for q in STATES:
        for k in neighbours(q):
            if -1 not in q+k and distance(k) < distance(q):
                assert t[k] < t[q]
    print("Neutral mean per founder", t[EMPTY])
    print("R, free hit, free stationary, charged hit, charged stationary")
    for angle in (-15, -10, 0, 10, 15):
        for n in (None, 32, 128):
            data = table(angle*pi/180, n)
            for M in (12, 120):
                for R in (0, 100, 500, 1000, 2000):
                    free = contest(data, M, R, 0.)
                    charged = contest(data, M, R, .01)
                    if angle == 10 and n is None and M == 120:
                        print(R, *("%.9g" % v for v in free+charged))


if __name__ == "__main__":
    main()
