"""Exact seven-state circuit assembly. Python 3.10+, assertions enabled."""
from fractions import Fraction as Q
from collections import Counter
from itertools import combinations

pairs = list(combinations(range(8), 2))
names = ['0', '1', 'adjacent', 'disjoint', 'triangle', 'path', 'loop']


def classify(edges):
    degrees = sorted(Counter(i//2 for e in edges for i in e).values())
    return {(0, ()): 0, (1, (1,1)): 1, (2, (1,1,2)): 2, (2, (1,1,1,1)): 3,
            (3, (2,2,2)): 4, (3, (1,1,2,2)): 5, (4, (2,2,2,2)): 6}[len(edges), tuple(degrees)]


def targets(edges):
    used = {i for e in edges for i in e}
    connected = {(i//2, j//2) for i, j in edges}
    for i, j in pairs:
        if i in used or j in used or i//2 == j//2 or (i//2, j//2) in connected:
            continue
        yield edges | {(i, j)}


def lump():
    seen, todo, rates = set(), [frozenset()], {}
    while todo:
        e = todo.pop()
        if e in seen:
            continue
        seen.add(e)
        t = list(targets(e))
        todo.extend(t)
        jumps = (Counter(map(classify, t)), Counter(classify(e-{x}) for x in e))
        assert rates.setdefault(classify(e), jumps) == jumps
    assert [Counter(map(classify, seen))[i] for i in range(7)] == [1,24,96,48,32,192,48]
    return rates


def solve(rates, release, sample):
    rows = []
    for i in range(7):
        line = [Q(0)]*8
        line[i] = sample
        line[-1] = sample * (i == 6)
        for rate, jumps in zip((1, release), rates[i]):
            for j, count in jumps.items():
                line[j] -= rate*count
                line[i] += rate*count
        rows.append(line)
    work = [r[:] for r in rows]
    for i in range(7):
        w = work[i]
        work[i] = [x/w[i] for x in w]
        for j in range(7):
            if j != i:
                work[j] = [x-work[j][i]*y for x,y in zip(work[j], work[i])]
    u = [w[-1] for w in work]
    for r in rows:
        assert sum(a*b for a,b in zip(r,u)) == r[-1]
    assert all(0 <= x <= 1 for x in u)
    return u


if __name__ == "__main__":
    rates = lump()
    for d in (0, Q(1,1024), Q(1,16), 1):
        u = solve(rates, d, Q(1,100000))
        p = u[0]
        print(d, float(p), float(p**6), float(3*p**6*Q(99,100)**3*(1-(1-Q(25,108))**2)))
        if d == Q(1,1024):
            print(u)
            assert p > Q(99,100)
        else:
            assert 3*Q(2,5)*p**6 < Q(9,10)
