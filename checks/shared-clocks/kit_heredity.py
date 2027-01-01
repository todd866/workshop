"""Exact finite-depth, threshold and survival checks for KIT_HEREDITY.md."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt, lcm
from kit_descent import parent

R = F(1, 27)
MU = F(11629703, 11635488)


def rates(word):
    """Enumerate all circular pairs and both one-position marginals."""
    n = len(word)
    out = []
    for k in range(n):
        pairs = Counter(zip(word, word[k:] + word[:k]))
        assert pairs['A', 'B'] == pairs['B', 'A']
        for i in (0, 1):
            assert sum(v for pair, v in pairs.items() if pair[i] == 'B') == word.count('B')
        out.append(F(2 * pairs['A', 'B'], n))
    return out


def table(words, shuffle=False, distinct=False):
    first = int(distinct)
    counts = [len(w) - first for w in words[0]]
    size = lcm(*counts)
    bins = Counter(tuple(first + i * n // size for n in counts) for i in range(size))
    assert len(bins) == (136 if distinct else 138)
    rows = [[rates(w) for w in pair] for pair in words]
    out = []
    for (j, k), mass in bins.items():
        m = c = F(0)
        for a, b in rows:
            p, q = a[j], b[k]
            if shuffle:  # each account is shuffled afresh
                p = F(34, 67) if j else F(0)
                q = F(1295, 2556) if k else F(0)
                assert sum(a) == 66 * F(34, 67) and sum(b) == 71 * F(1295, 2556)
            m += (p + q) / 2
            c += p * q / 2  # condition on the same parent orientation
        assert 0 <= 2*c <= m <= 2 and m-c <= 1
        out.append((F(mass, size), m, c))
    assert sum(w for w, _, _ in out) == 1
    assert sum(w*m for w, m, _ in out) == (F(173669, 171252) if distinct else MU)
    if not distinct:
        assert sum(w for w, m, _ in out if m == 0) == F(1, 72)
    return out


def score(rows, r=R, loss=0):
    return sum(w*(1-r)*m*(1-loss)/(1-r*m*(1-loss)) for w, m, _ in rows)


def finite(rows, r=R, depth=6):
    s = [F(1)] * len(rows)
    S = F(1)
    history = []
    for _ in range(depth):
        z = [r*x + (1-r)*S for x in s]
        new = [v*(m-c*v) for v, (_, m, c) in zip(z, rows)]
        assert all(0 <= x <= y for x, y in zip(new, s))
        s = new
        S = sum(x*w for x, (w, _, _) in zip(s, rows))
        history.append(S)
    return history


def residual(rows, r, S, lower):
    """Enclose E[z_i(S)/S] - 1 using rational bounds on every radical."""
    scale = 10**22
    total = F(-1)
    for w, m, c in rows:
        a = 1-r*m
        x = a*a + 4*r*c*(1-r)*S
        root = F(isqrt(x.numerator * scale**2 // x.denominator), scale)
        assert root*root <= x < (root + F(1, scale))**2
        if lower:
            root += F(1, scale)
        total += w*2*(1-r)/(a + root)
    return total


def bracket(rows, r, lo, hi):
    assert 0 < lo < hi < 1 and score(rows, r) > 1
    assert residual(rows, r, lo, True) > 0 > residual(rows, r, hi, False)
    print("survival bracket", r, float(lo), float(hi))


def check():
    for incumbent in range(3):
        fresh = list(product(range(3), repeat=3))
        assert F(sum(x == (incumbent,)*3 for x in fresh), len(fresh)) == R
    words = [[w for _, _, w in parent(t)[1]] for t in ('AB', 'BA')]
    assert all([(w.count('A'), w.count('B')) for w in pair] == [(34, 33), (37, 35)]
               for pair in words)
    ordered, shuffled = [table(words, sh) for sh in (False, True)]
    assert MU < 1 < MU + R/72
    for rows, crit in [(ordered, '0.0116115618621'), (shuffled, '0.0346494165805')]:
        assert score(rows, 0) == MU
        assert score(rows, F(crit)) < 1 < score(rows, F(crit)+F(1, 10**13))
        assert (1-R)*(score(rows)-1) == MU-1+R*sum(w*(m-1)**2/(1-R*m) for w,m,_ in rows)
        assert score(rows) > 1
    variance = sum(w*(m-1)**2 for w,m,_ in ordered)
    assert variance == F(4766772736, 4824**3)
    assert MU + variance/81 > 1 > MU + variance/241
    assert score(ordered, F(1,81)) > 1 > score(shuffled, F(1,81))
    assert score(ordered, F(1,243)) < 1
    bracket(ordered, R, F('0.0043763786371'), F('0.0043763786372'))
    bracket(shuffled, R, F('0.0001351724996'), F('0.0001351724997'))
    bracket(ordered, F(1,81), F('0.0001247'), F('0.0001249'))
    for distinct in (False, True):
        a, b = [table(words, sh, distinct) for sh in (False, True)]
        for r in (0, R):
            diffs = []
            for h, (p, q) in enumerate(zip(finite(a, r), finite(b, r)), 1):
                assert p*(1-q/2) - q*(1-p/2) == p-q
                diffs.append(p > q)
                print("distinct", distinct, "retain", r, "depth", h, float(p), float(q), float(p-q))
            before = 5 if distinct else 3
            assert diffs == ([False]*before + [True]*(6-before) if r else [False]*6)
            assert all(x != y for x,y in zip(finite(a, r), finite(b, r)))
        if distinct:
            for rows, crit in [(a, '0.014987100884'), (b, '0.013917279422')]:
                assert score(rows, R, F(crit)) > 1 > score(rows, R, F(crit)+F(1, 10**12))
            assert score(a, R, F('0.0145')) > 1 > score(b, R, F('0.0145'))
    print("All checks passed. Comparisons use exact fractions, decimals are for display.")


if __name__ == '__main__':
    check()
