"""Exact ordering checks and an independent finite rotor race. Python 3.10+."""
from fractions import Fraction
from itertools import combinations, permutations
from math import cos, sin, sqrt, factorial

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def balanced(n):
    return sum(4*sum(r) == n*(n+1)
               for r in combinations(range(1, n+1), n//2))


def ordering():
    # Scaled integer weights. One extra edge for each designated pair.
    edges = ((0, 2, 4), (1, 3, 3), (4, 6, 2), (5, 7, 1))
    best = ((0, 7), (1, 6), (2, 5), (3, 4))
    scores = []
    for ranks in permutations(range(8)):
        c = [40*(2*r-7) for r in ranks]
        nested = True
        for (i, j, w), pair in zip(edges, best):
            a, b = sorted((i, j), key=ranks.__getitem__)
            c[a] -= w
            c[b] += w
            nested &= (ranks[a], ranks[b]) == pair
        if nested:
            assert sum(c[::2]) == sum(c[1::2]) == 0
            assert all((ranks[i]-ranks[j])*(c[i]-c[j]) > 0
                       for i, j in combinations(range(8), 2))
        scores.append((dot(c, c), nested))
    high = max(v for v, _ in scores)
    gap = high-max(v for v, ok in scores if not ok)
    assert len(scores) == factorial(8)
    assert all((v == high) == ok for v, ok in scores)
    assert sum(ok for _, ok in scores) == 16 and gap >= 160
    # For 12 extra intra-class weights each less than 2/100000,
    # |delta c| <= 6/100000 at every coordinate. Compare two orderings.
    assert 2*8*(2*710000*6+6**2)*1600 < gap*100000**2
    print("Eight rotors: orders, maxima, gap / 1600", len(scores), 16, gap)


def exact_rank(rows):
    # Rational Gaussian elimination, with no tolerance for nearly equal rates.
    pivots = {}
    for values in rows:
        row = list(map(Fraction, values))
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in pivots:
                pivots[j] = [x/row[j] for x in row]
                break
            row = [x-row[j]*v for x, v in zip(row, pivots[j])]
    return len(pivots)


def independent():
    # Coefficients of 1, alpha, ..., alpha^48 in Q[alpha], alpha^49=2.
    # Common factors (including the factor of 1/8 for inertia) do not affect rank.
    ranks = (0, 1, 7, 6, 2, 3, 5, 4)
    rows = [[0]*49 for _ in range(32)]
    exponent = 0
    for site in range(4):
        start = 8*site
        for j, r in enumerate(ranks):
            rows[start+j][0] = 100000*(2*r-7)
        for i, j, w in ((0, 2, 4), (1, 3, 3), (4, 6, 2), (5, 7, 1)):
            rows[start+i][0] -= 2500*w
            rows[start+j][0] += 2500*w
        for i, j in combinations(range(8), 2):
            if (i-j) % 2 == 0:
                exponent += 1
                a, b = sorted((i, j), key=ranks.__getitem__)
                rows[start+a][exponent] = -1
                rows[start+b][exponent] = 1
        for parity in (0, 1):
            group = rows[start+parity:start+8:2]
            assert all(sum(col) == 0 for col in zip(*group))
    assert exponent == 48
    assert exact_rank(rows) == 24
    assert exact_rank([r[:1] for r in rows]) == 1
    print("Exact ranks before and after the algebraic perturbation", 1, 24)


def race(patterns, step):
    # Four rotors of inertia four per site. Initial angles zero.
    # The first contestant follows the exact envelope. Integrate the other.
    m = len(patterns)
    E = 5*m/2
    W = 7*E/16
    n = 4*m
    sig = (1, -1, 1, -1)
    b = [x for p in patterns for x in p]
    assert all(sorted(p) == [-3, -1, 1, 3] for p in patterns)
    y = [0.]*n+[x/4 for x in b]+[0.]

    def ports(v):
        return [dot(sig, v[j:j+4]) for j in range(0, n, 4)]

    def rhs(z):
        v = z[n:2*n]
        p, u = ports(z), ports(v)
        x = list(map(cos, p))
        torque = [-sin(a)*(2*x[i]+x[i-1]+x[(i+1) % m])/4-2*u[i]
                  for i, a in enumerate(p)]
        # Load acts on the displacement ordering, checked at every RK stage.
        for j in range(0, n, 4):
            assert all(z[a] == z[d] or (z[a]-z[d])*(b[a]-b[d]) > 0
                       for a, d in combinations(range(j, j+4), 2))
        return v+[(sig[j % 4]*torque[j//4]-b[j])/4 for j in range(n)]+[2*dot(u, u)]

    def advance(h):
        def stage(k, dt):
            return rhs([x+dt*f for x, f in zip(y, k)])
        a = rhs(y)
        g = stage(a, h/2)
        c = stage(g, h/2)
        d = stage(c, h)
        return [x+h*(i+2*j+2*k+l)/6 for x, i, j, k, l in zip(y, a, g, c, d)]

    def top(t):
        return E*(2*t-t*t)

    def lifted(z):
        return sum(abs(z[a]-z[d]) for j in range(0, n, 4)
                   for a, d in combinations(range(j, j+4), 2))

    t = 0.
    while t < .25:
        new = advance(step)
        if lifted(new)+top(t+step) >= W:
            lo, hi = 0., step
            for _ in range(45):
                mid = (lo+hi)/2
                if lifted(advance(mid))+top(t+mid) < W:
                    lo = mid
                else:
                    hi = mid
            y = advance(hi)
            t += hi
            break
        t += step
        y = new
    z = lifted(y)
    v = y[n:2*n]
    x = list(map(cos, ports(y)))
    U = sum(.5-(a+x[i-1])**2/8 for i, a in enumerate(x))
    assert abs(2*dot(v, v)+U+z+y[-1]-E) < 1e-9
    assert abs(z+top(t)-W) < 1e-11
    if all(dot(p, sig) == 0 for p in patterns):
        assert abs(top(t)/W-.5) < 1e-11
    else:
        assert top(t)/W > .500001
    return t, top(t)/W, y[-1]


if __name__ == "__main__":
    counts = [balanced(n) for n in range(4, 19, 2)]
    assert all((k > 0) == (n % 4 == 0) for n, k in zip(range(4, 19, 2), counts))
    print("Balanced subsets, even n=4..18", counts)
    ordering()
    independent()
    winner = (-3, -1, 3, 1)
    table = {}
    for p in permutations((-3, -1, 1, 3)):
        coarse, fine = (race([p]*4, h) for h in (.004, .002))
        assert max(abs(a-b) for a, b in zip(coarse, fine)) < 1e-8
        key = abs(dot(p, (1, -1, 1, -1)))
        if key in table:
            assert abs(table[key][1]-fine[1]) < 1e-10
        table[key] = fine
    assert set(table) == {0, 4, 8}
    print("Alternating rank sum: stop, leader share, rival radiation", table)
    print("One scrambled site", race([winner]*3+[(-3, 1, -1, 3)], .002))
    assert 1-sqrt(1-7/16) == .25
