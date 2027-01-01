"""Exact grids for two-mode detection, prediction and bounded readout error."""
from fractions import Fraction as F
from itertools import combinations, product


def wave(q, x, y):
    w = [F(x), F(y)]
    for _ in range(14):
        w.append(q*w[-1]-w[-2])
    return w


def rows(w):
    return [(w[i], w[i-1]+w[i+1]) for i in range(1, len(w)-1)]


def det(a, b):
    return a[0]*b[1]-a[1]*b[0]


def strength(w):
    return max(abs(det(a, b)) for a, b in combinations(rows(w), 2))


def fit(w):
    rs = rows(w)
    i, j = max(combinations(range(1, 5), 2), key=lambda ij: abs(det(rs[ij[0]], rs[ij[1]])))
    x, s = rs[i]
    y, t = rs[j]
    u, v = (rs[k-1][1]+rs[k+1][1] for k in (i, j))
    return (x*v-y*u)/(x*t-y*s), (s*v-t*u)/(x*t-y*s)


def certified(w, e):
    return strength(w) > 8*max(map(abs, w))*e+4*e*e


starts = [a for a in product((-1, 0, 1), repeat=2) if any(a)]
qs = [F(i, 2) for i in range(-3, 4)]
n = blind = 0
for q, r in combinations(qs, 2):
    for a, b in product(starts, repeat=2):
        w = [x+y for x, y in zip(wave(q, *a), wave(r, *b))]
        blind += strength(w[:5]) == 0
        assert strength(w[:6]) > 0
        p, d = fit(w[:8])
        assert (p, d) == (q+r, q*r)
        for i in range(8, len(w)):
            assert w[i] == p*(w[i-1]+w[i-3])-(2+d)*w[i-2]-w[i-4]
        n += 1
print(n, 'pairs, five-sample misses', blind)
assert n == 1344 and blind > 0
for e in [F(1, 100), F(1, 20)]:
    for gap in [F(0), F(1, 4), F(1, 2), F(1)]:
        w = [x+y for x, y in zip(wave(0, 0, 1), wave(gap, 0, 1))][:6]
        hits = sum(certified([v+s*e for v, s in zip(w, signs)], e)
                   for signs in product((-1, 1), repeat=6))
        if not gap:
            assert hits == 0
        print('error', e, 'gap', gap, 'certificates', hits, '/64')
