"""Exact pairwise resource accounting, then illustrative deterministic trajectories."""
from fractions import Fraction as F
from itertools import product


def game(p):
    pay = [[F(0) for _ in range(3)] for _ in range(3)]
    hits = [F(0)] * 3
    for changes in product((-1, 1), repeat=3):
        prob = F(1)
        target = [1]
        for change in changes:
            prob *= (1 + change*p)/2
            target.append(target[-1]*change)
        for t in range(4):
            ok = [target[r if r <= t else 0] == target[t] for r in (1, 2, 3)]
            for i in range(3):
                if ok[i]:
                    hits[i] += prob
                    for j in range(3):
                        pay[i][j] += prob / (1 + ok[j])
    return pay, hits


def equilibrium(p):
    z = 20+12*p
    return [(1-p)*(8+6*p)/z, (6+20*p+6*p*p)/z, 6*(1-p)/z]


def check(p):
    g, h = game(p)
    f = (1-p)/2
    assert h[0] == h[2] and h[1]-h[0] == p*f
    scores = [[0, 3, 3+p], [3+3*p, 3*p, 2+4*p], [3+p, 2+p, 0]]
    for j in range(3):
        for i in range(3):
            assert 4*(g[i][j]-g[0][j]) == f*(scores[i][j]-scores[0][j])
    if p == 1:
        assert all(v == 2 for row in g for v in row)
        return
    mix = equilibrium(p)
    assert sum(mix) == 1 and min(mix) > 0
    assert (mix[1] > F(1, 2)) == (3*p*p+7*p > 2)
    assert len({sum(a*b for a, b in zip(row, mix)) for row in g}) == 1
    for a in range(11):
        for b in range(11-a):
            y = [F(t, 10) for t in (a, b, 10-a-b)]
            d = [v-u for u, v in zip(mix, y)]
            gain = sum(d[i]*g[i][j]*y[j] for i in range(3) for j in range(3))
            assert 4*gain == -f*(4*d[0]**2+2*d[1]**2+2*(1+p)*d[2]**2)


def trajectory(g, start, steps):
    g = [list(map(float, row)) for row in g]
    y = start
    for _ in range(steps):
        weights = [v*sum(a*b for a, b in zip(row, y)) for v, row in zip(y, g)]
        y = [v/sum(weights) for v in weights]
    return y


if __name__ == "__main__":
    for i in range(101):
        check(F(i, 100))
    for m in (1, 7, 12, 13, 64):
        p = F(9, 10)**m
        check(p)
        g, h = game(p)
        eq = equilibrium(p)
        print(m, [round(float(v)*100, 3) for v in eq])
        for start in ([.98, .01, .01], [.01, .98, .01], [.01, .01, .98]):
            y = trajectory(g, start, 20000)
            assert max(abs(a-b) for a, b in zip(y, eq)) < 1e-5
        if m == 7:
            print("private", trajectory([[v]*3 for v in h], [.98, .01, .01], 1000))
            print("absent late", trajectory(g, [.5, .5, 0], 1000))
