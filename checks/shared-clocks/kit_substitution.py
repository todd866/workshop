"""Exact takeover, stationary current and discovery bounds for KIT_SUBSTITUTION.md.
Run with Python 3.10+ and assertions enabled. No simulation or external packages.
"""
from fractions import Fraction as F
from functools import cache
from itertools import product

import kit_neighbours as G

K, X, W = G.K, G.X, G.W
SCALE = 10**32
BITS = range(6)
CYCLE = (0, 1, 3, 2)
PAIRS = ((0, 2), (4, 5))


def flip(code, bit):
    return code ^ (1 << bit)


def pair(code, bits):
    i, j = bits
    return ((code >> i) & 1) + 2*((code >> j) & 1)


def structure():
    K.ORDERS.update({(K.N, x): K.path(x, K.N) for x in K.BANKS})
    assert K.N == 30 and W == 46
    for code in G.RULES:
        a, l, r = G.contrasts(code, 0)
        assert a == -30*code.bit_count()
        assert l+r == 3*(30*((code >> 1) & 1) + 29*((code >> 3) & 1)
                         + sum((0, 29, 30, 30)[pair(code, b)] for b in PAIRS))
    edges = {}
    for x, b in product(G.RULES, BITS):
        y = flip(x, b)
        a, l, r = G.contrasts(y, x)
        edges.setdefault((a, 2*a+l+r), (x, y))
    assert set(edges) == {(s*30, s*(60-3*d)) for s in (-1, 1) for d in (0, 1, 29, 30)}
    return edges


@cache
def contest(n, a, j):
    """Mutant fixation probability and mean vacancies to either outcome from one."""
    c, d, u, v = X+a, X-a, 2*X+j, 2*X-j
    z = F(v, u)**(n-4)
    middle = (F(X*d, j*c)*(1-z) if j else F(d*(n-4), c))
    h = 1 + F(X, c) + middle + F(d*(X+d), c*c)*z
    prod = den = F(1)
    loss = total = F(0)
    special = {1: (2*c, 2*X), 2: (u, 2*d), n-2: (2*c, v), n-1: (2*X, 2*d)}
    for i in range(1, n):
        up, down = special.get(i, (u, v))
        assert min(up, down) > 0 and up+down <= 2*n*X
        prod *= F(down, up)
        loss = (down*loss+2*n*X)/up
        den += prod
        total += loss
    assert den == h and prod == F(d, c)**2*z and h > 1
    return 1/h, total/h


def fix(n, x, y):
    a, l, r = G.contrasts(y, x)
    return contest(n, a, 2*a+l+r)[0]


def stationary(n):
    """Four spanning trees per root, dropping a different cycle edge each time."""
    def embed(i):
        return (i & 1) + 4*(i >> 1)
    p = [fix(n, embed(x), embed(y)) for x, y in zip(CYCLE, CYCLE[1:]+CYCLE[:1])]
    q = [fix(n, embed(y), embed(x)) for x, y in zip(CYCLE, CYCLE[1:]+CYCLE[:1])]
    ratio = F(2619*2535*2652*2562, 2565*2649*2532*2622)
    assert ratio > 1 and p[0]*p[1]*p[2]*p[3] == ratio**(n-4)*q[0]*q[1]*q[2]*q[3]
    weights = {}
    for i, state in enumerate(CYCLE):
        weights[state] = (q[i]*q[(i+1)%4]*q[(i+2)%4] + p[i-1]*q[i]*q[(i+1)%4]
                          + p[i-1]*p[i-2]*q[i] + p[i-1]*p[i-2]*p[i-3])
    pi = {s: v/sum(weights.values()) for s, v in weights.items()}
    flux = {(pi[x]*p[i]-pi[CYCLE[(i+1)%4]]*q[i])/6 for i, x in enumerate(CYCLE)}
    assert len(flux) == 1 and min(flux) > 0
    mass = pi[2]**2
    for b in (1, 3):
        f, g = fix(n, 0, 1 << b), fix(n, 1 << b, 0)
        mass *= f/(f+g)
    return mass, min(flux), p[0]/(p[0]+q[3]), q[0]+p[1]


def hit(n, exponent, targets=(W,), two=False):
    """Absorb at W. All entries rounded down, including after each squaring."""
    rows = []
    for x in G.RULES:
        r = [F(0)]*64
        if x not in targets:
            for b in BITS:
                y = flip(x, b)
                r[y] = fix(n, x, y)/(12 if two else 6)
                if two:
                    for i in range(b):
                        z = flip(y, i)
                        r[z] = fix(n, x, z)/30
        r[x] = 1-sum(r)
        assert r[x] > 0
        rows.append([int(e*SCALE) for e in r])
    out = {}
    for i in range(exponent+1):
        low = F(sum(rows[0][x] for x in targets), SCALE)
        high = low + 1-F(sum(rows[0]), SCALE)
        assert 0 <= low <= high <= 1 and high-low <= F(64*(2**(i+1)-1), SCALE)
        out[2**i] = low, high
        if i != exponent:
            cols = list(zip(*rows))
            rows = [[sum(a*b for a, b in zip(row, col))//SCALE for col in cols]
                    for row in rows]
    return out

def score(x):
    a, l, r = G.contrasts(x, 0)
    return 2*a + l+r


def drain(x):
    """One last collection on both ports, no extra transmissions."""
    deliveries = 0
    for s in K.SIDES:
        for start in K.BANKS:
            moves = K.ORDERS[K.N, start]
            word = [K.on((x >> (3*s)) % 8, b) for i, b in moves if i == s]
            deliveries += K.shipments(moves+[(1-s, 0)], s, word)[1]
    return 3*deliveries-60*x.bit_count()


def controls(edges):
    peaks = tuple(x for x in G.RULES if all(score(x) > score(flip(x, b)) for b in BITS))
    assert peaks == (27, 30, 43, 46)
    assert [score(x) for x in peaks] == [111, 114, 114, 117]
    drained = [drain(x) for x in G.RULES]
    assert max(drained) == 120
    assert tuple(x for x in G.RULES if drained[x] == 120) == peaks
    both = dict(edges)
    for x in G.RULES:
        for b in BITS:
            for i in range(b):
                y = flip(flip(x, b), i)
                a, l, r = G.contrasts(y, x)
                both.setdefault((a, 2*a+l+r), (x, y))
    assert len(both) == 35
    for key, (x, y) in both.items():
        for n in (9, 12):
            p, t = contest(n, *key)
            assert p == G.probability(n, y, x)
            rank, slope = F(0), t
            for i in range(1, n):
                rank += slope
                u, d = G.direct((1,)*i+(0,)*(n-i), y, x)
                assert (u, d) == G.rates(n, i, y, x)
                assert rank > 0
                slope = (d*slope-2*n*X)/u
            assert rank+slope == 0
    return peaks, both


def main():
    edges = structure()
    peaks, both = controls(edges)
    print("Final pickup makes all four peaks tie. Checked 35 effects.")
    def limit(j):
        return F(1266*j, 2562*j + 1296*1326)
    assert (limit(30)/(limit(27)+limit(30)))**2 == F(3044280625, 11034662116)
    for n in (9, 32, 128, 256, 512, 1024):
        mass, current, _, _ = stationary(n)
        one = hit(n, 18 if n == 1024 else 12)
        any_peak = hit(n, 12, peaks)[4096][0]
        assert any_peak > F(99999, 100000)
        print(n, "stationary", float(mass), "flux", float(current),
              "hit", float(one[4096][0]), "any peak", float(any_peak))
    n = 1024
    k = 65536
    two = hit(n, 16, two=True)
    slow = max(contest(n, *key)[1] for key in edges)
    fast = max(contest(n, *key)[1] for key in both)
    assert slow < 983757 and fast < 1049012
    assert one[4*k][1] < F(275884, 10**6)
    assert two[k][0] > F(994756, 10**6)
    p, q = F(3, 2*10**14), F(1, 10**14)
    deadline = 2*k*10**14
    assert deadline*p == 3*k and deadline*q == 2*k and p == 3*q/2
    upper = one[4*k][1] + 4*k*p*slow + F(3, k)
    lower = two[k][0] - k*q*fast - F(2, k)
    assert upper < F(28, 100) and lower > F(994, 1000)
    print("deadline", deadline, "equal expected flips", deadline*p)
    print("one upper", float(upper), "mixed lower", float(lower))


if __name__ == "__main__":
    main()
