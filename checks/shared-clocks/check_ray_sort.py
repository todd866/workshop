"""Reproduce CLOCK_RAY_SORT.md with the Python standard library."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod
from random import Random


def laws(k):
    for p in permutations(range(1, k+1)):
        for signs in product((1, -1), repeat=k):
            yield tuple(s*i for i, s in zip(p, signs))


def response(a, b, law):
    return [r + (1 if t > 0 else -1)*b[abs(t)-1] for r, t in zip(a, law)]


def changes(law):
    for i in range(len(law)):
        yield law[:i] + (-law[i],) + law[i+1:]
    for i, j in combinations(range(len(law)), 2):
        x = list(law)
        x[i], x[j] = x[j], x[i]
        yield tuple(x)


def gap(row):
    s = sorted(row)
    return min(y-x for x, y in zip(s, s[1:]))


def recover(a, b):
    # Work in twice the energy so that even odd sums are exact.
    k = len(a)
    total = 2*sum(t*t for t in a+b)
    target = tuple(range(1, k+1))
    margin = min((a[i+1]-a[i])*(b[i+1]-b[i]) for i in range(k-1))
    v = [0]
    for i in range(k-1):
        v.append(v[-1] + (a[i]+a[i+1])*(b[i+1]-b[i]))
    for i in range(k):
        for j in range(k):
            slack = 2*a[i]*(b[i]-b[j])+v[j]-v[i]
            assert slack == 0 if i == j else slack >= margin
    work = {}
    for p in laws(k):
        r = response(a, b, p)
        energy = sum(x*x for x in r)
        assert energy + sum((2*u-x)**2 for u, x in zip(a, r)) == total
        work[p] = energy
    assert max(work, key=work.get) == target
    assert work[target]-max(f for p, f in work.items() if p != target) == 2*margin
    assert all(any(work[q] > f for q in changes(p)) for p, f in work.items() if p != target)
    return work


def selection():
    a, b = [300, 331, 362, 393], [100, 129, 158, 187]
    work = recover(a, b)
    states = list(work)
    assert len(states) == 384 and min(gap(response(a, b, p)) for p in states) == 2
    index = {p: i for i, p in enumerate(states)}
    best = index[(1, 2, 3, 4)]
    start = index[(-4, -3, -2, -1)]
    adj = [[index[q] for q in changes(p)] for p in states]
    assert all(i in adj[j] for i, ns in enumerate(adj) for j in ns)
    scores = list(work.values())
    delta = Q(2*31*29, max(scores))
    mu = Q(1, 5000)
    assert 0 < mu < delta
    print("Relative gap", delta, "asymptotic share floor", float(1-mu/delta))
    x = [float(i == start) for i in range(len(states))]
    m = float(mu)
    passed = None
    for t in range(1, 10001):
        z = [p*f for p, f in zip(x, scores)]
        norm = sum(z)
        x = [((1-m)*p + m/10*sum(z[j] for j in adj[i]))/norm
             for i, p in enumerate(z)]
        assert abs(sum(x)-1) < 1e-11
        if x[best] >= .9 and passed is None:
            passed = t
        if t in (100, 1000, 5000, 10000):
            print(t, "best share", format(x[best], ".8g"))
    print("First above 90 percent", passed)
    assert passed is not None and x[best] >= 0.9
    # Vary the fraction replaced at each opportunity. No synchronised sweep.
    x = [float(i == start) for i in range(len(states))]
    c = float(delta/(delta-mu))
    decay = float((delta-mu)/(1-mu))
    for t in range(1, 20001):
        fraction = [.15, .8, .4, .2][t % 4]
        z = [p*f for p, f in zip(x, scores)]
        norm = sum(z)
        y = [((1-m)*p + m/10*sum(z[j] for j in adj[i]))/norm
             for i, p in enumerate(z)]
        old = x[best]
        if 0 < old < 1/c:
            assert y[best] > old
        x = [(1-fraction)*p+fraction*q for p, q in zip(x, y)]
        if old > 0:
            assert 1/x[best] <= (c+(1-fraction*decay)*(1/old-c))*(1+1e-12)
    print("Variable turnover at 20000", x[best])
    assert x[best] > .9
    return len(states)


def spacing():
    assert 1 - Q(15*16**2, 2*100**2) == Q(101, 125)
    q = prod(1-Q(i, 200) for i in range(16))
    assert q < Q(11, 20)
    print("Shuffled probability upper bound", float(q))
    rng = Random(10278)
    M = 10**12
    for k in (16, 64, 256):
        n = 12000 if k == 16 else 2000
        ranked, unsorted = [], []
        for _ in range(n):
            a = [rng.randrange(M) for _ in range(k)]
            b = [rng.randrange(M) for _ in range(k)]
            unsorted.append(gap([x+y for x, y in zip(a, b)]))
            ranked.append(gap([x+y for x, y in zip(sorted(a), sorted(b))]))
        print(k, n, "median minimum gap, ranked and shuffled",
              *(round(sorted(g)[n//2]/M, 9) for g in (ranked, unsorted)))
        if k == 16:
            print("16 rows, gap >= 0.01", *(sum(100*d >= M for d in g)
                                               for g in (ranked, unsorted)))


if __name__ == "__main__":
    # A cycle and its inverse have different losses. Symmetrising would change the gap.
    assert 1+4+12-(2+8+3) != 1+4+12-(4+2+6)
    count = selection()
    count += len(recover([300, 306, 321, 351, 377, 398],
                         [102, 112, 122, 158, 160, 189]))
    print(count, "signed wirings exhaustively checked")
    spacing()
