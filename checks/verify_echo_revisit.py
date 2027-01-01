"""Exact three-report evidence and transfer to a fresh hidden label."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from verify_echo_common import law

LABELS = range(5)


def observations(q, t, r):
    joint, _ = law(q, F(t))
    table = Counter()
    for (x, y, z), p in joint.items():
        for w in LABELS:
            table[y, z, w] += p*(r*(1-q if x == w else q/4)+(1-r)/5)
    assert sum(table.values()) == 1
    return table


def pair(table, i, j):
    out = Counter()
    for key, p in table.items():
        out[key[i], key[j]] += p
    return out


def margin(table):
    return sum(p for (y, z, w), p in table.items() if y != z and w in (y, z))


def forecast(q, t, choose_report):
    # Apply the rule to a new source in the same environment.
    joint, _ = law(q, F(t))
    out = 0
    for y, z in product(LABELS, repeat=2):
        if y == z:
            out += joint[y, y, z]
        else:
            absent = next(i for i in LABELS if i not in (y, z))
            out += choose_report*joint[y, y, z]+(1-choose_report)*joint[absent, y, z]
    return out


def check(q, r):
    tables = [observations(q, t, r) for t in (0, q/2)]
    a, b = tables
    assert all(pair(a, i, j) == pair(b, i, j) for i, j in combinations(range(3), 2))
    assert margin(b)-margin(a) == q*r*(1-5*q/4)
    if r == 0:
        assert a == b
    best = sum(max(a[k], b[k]) for k in a)/2
    assert best == F(1, 2)+F(3, 4)*q*r*(1-5*q/4)
    h0, h1 = (margin(t)/q for t in tables)
    baseline = (forecast(q, 0, 1)+forecast(q, q/2, 1))/2
    assert baseline == 1-q
    learned = (forecast(q, 0, h0)+forecast(q, q/2, h1))/2
    assert learned-baseline == q*(13*r*(4-5*q)-12)/240
    # Search all maps from the 125 observed words to two candidate actions.
    # The objective separates by word, so compare posterior payoffs directly.
    choices = {word for word in a if 2*a[word] > 3*b[word]}
    gain = sum((2*a[w]-3*b[w] for w in choices), F(0))*q/12
    if q == F(2, 25):
        expected = {w for w in a if len(set(w)) == 3} if r > F(10, 39) else set()
        assert choices == expected
        assert gain == max(0, q*(learned-baseline))
    return best, baseline, learned


if __name__ == '__main__':
    for q in (F(1, 100), F(2, 25), F(1, 4), F(1, 2)):
        for r in (F(0), F(1, 4), F(10, 39), F(1, 2), F(1)):
            best, base, trained = check(q, r)
            print(q, r, 'one-block classification, default, after disagreement',
                  *(float(x) for x in (best, base, trained)))
    for n in (1, 8, 36):
        q = F(2, 25)
        _, base, trained = check(q, F(1))
        print('blocks', n, 'accuracy', float(base+(trained-base)*(1-(1-q)**n)))
