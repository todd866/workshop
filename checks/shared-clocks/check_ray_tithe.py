"""Independent finite covariance equations and funding checks for RayTithe."""
from fractions import Fraction as F
from itertools import combinations_with_replacement as pairs
from math import ceil, exp, log, sqrt
from random import Random


def formula(n, t, parity):
    b, q = t*t, (1-t)/(1+t)
    H = (1+parity*q**n)/(1-parity*q**n)
    J = (H/t-1)/(1-b)
    L = (1-2*b*J)/(1-b)
    delta = b*(2-b)
    D = 2-b+(b+delta)*L
    return delta*(J+L)/D, D, H


def direct(n, t, s):
    """Solve C = I/n + average(M C M^T) for individual contact matrices.
    Independent coordinates for every unordered pair. No Fourier symmetry.
    """
    r = 1-t*t
    ij = list(pairs(range(n), 2))
    idx = {p: i for i, p in enumerate(ij)}
    dim = len(ij)
    mat = [[F(0)]*(dim+1) for _ in ij]
    for k, (i, j) in enumerate(ij):
        mat[k][k] = F(n)
        mat[k][-1] = F(i == j)
    for i in range(n):
        j = (i+1)%n
        rows = [[(k, F(1))] for k in range(n)]
        rows[i] = [(i, r/2), (j, s[i]*r/2)]
        rows[j] = [(i, s[i]*r/2), (j, r/2)]
        for k, (l, m) in enumerate(ij):
            for p, a in rows[l]:
                for q, b in rows[m]:
                    mat[k][idx[min(p, q), max(p, q)]] -= a*b
    for i in range(dim):
        row = mat[i]
        pivot = row[i]
        assert pivot
        row[i:] = [v/pivot for v in row[i:]]
        for j, other in enumerate(mat):
            if j != i and other[i]:
                scale = other[i]
                other[i:] = [v-scale*w for v, w in zip(other[i:], row[i:])]
    def cov(i, j):
        return mat[idx[min(i, j), max(i, j)]][-1]
    stores = [F(0)]*n
    lost = F(0)
    for i in range(n):
        j = (i+1)%n
        v = cov(i, i)+cov(j, j)
        c = 2*s[i]*cov(i, j)
        gained = (1-r*r)*(v+c)/(4*n)
        stores[i] += gained
        stores[j] += gained
        lost += (v-c)/(2*n)
    assert sum(stores)+lost == 1
    assert len(set(stores)) == 1
    return sum(stores)


def exercise():
    count = 0
    for n in range(4, 9):
        for t in (F(1, 64*n), F(1, 16), F(1, 2), F(9, 10)):
            for sign in (-1, 1):
                s = [1]*n
                s[1] = s[3] = -1
                s[-1] *= sign
                w, _, _ = formula(n, t, sign)
                assert direct(n, t, s) == w
                count += 1
    print("independent exact covariance solutions", count)
    for n in range(4, 161):
        t = F(1, 64*n)
        wp, dp, hp = formula(n, t, 1)
        wm, dm, hm = formula(n, t, -1)
        assert wp*n >= F(3, 4) and wm*n <= F(1, 2048)
        assert (wp-wm)*dp*dm*t == 2*t*t*(2-t*t)*(hp-hm)
    for n in (4, 8, 16, 32, 64):
        wp, _, _ = formula(n, F(1, 16), 1)
        wm, _, _ = formula(n, F(1, 16), -1)
        print("fixed load", n, *(round(float(z), 8) for z in (wp, wm, wp-wm)))


def fresh():
    # Every sequence of numbers of fresh ends, including just one at a time.
    def rec(n, left, total, sq):
        if not left:
            assert 2*total == n*n-sq and 4*total >= n*n
            return 1
        return sum(rec(n, left-r, total+r*(left-r), sq+r*r)
                   for r in range(1, min(2, left)+1))
    print("fresh counts", sum(rec(n, n, 0, 0) for n in range(4, 19)))


def price(n):
    t = F(1, 64*n)
    b = t*t
    h = F(2, 3*1024*n*n)
    turns = ceil(n*log(256*n)/(2*b*(2-b)))
    reserve = 4*ceil(log(300*n))
    period = ceil(12*ceil(log(300*n))/h)
    cost = period*h
    fail = n*(exp(-reserve/4)+exp(-float(cost)/4)+exp(-float(cost)/12))
    assert fail < .01
    print("price example", n, "contacts/drive", turns, "drives", period,
          "h", h, "reserve buffer", reserve, "site cost", cost,
          "bound", round(fail, 6))


def race():
    # An illustration at a larger load, outside the sufficient theorem range.
    m, trials, contacts = 110, 64, 600
    cost, fee, reserve = .40, .002, .05
    # All teams receive identical inputs and encounter sequences in each race.
    rng = Random(739641)
    scores = [[0]*4 for _ in range(3)]
    failures = 0
    for _ in range(trials):
        signs = [[1, 1, 1, -1], [1, 1, 1, -1], [1]*4, [1, 1, 1, -1]]
        accounts = [[0.]*4 for _ in signs]
        dates = [[m+1]*4 for _ in signs]
        alive = True
        for turn in range(1, m+1):
            if min(accounts[0])+reserve < fee and alive:
                alive = False
                failures += 1
            initial = [rng.uniform(-1, 1)*sqrt(.5) for _ in range(4)]
            edges = [rng.randrange(4) for _ in range(contacts)]
            for team, s in enumerate(signs):
                if team == 0 and not alive:
                    continue
                x = initial.copy()
                r = 0. if team == 3 else 255/256
                w = 1-r*r
                income = [0.]*4
                dissipated = 0.
                for i in edges:
                    j = (i+1)%4
                    d = (x[i]-s[i]*x[j])*.5
                    a = x[i]-d
                    x[i] = r*a
                    x[j] = s[i]*x[i]
                    income[i] += w*a*a
                    income[j] += w*a*a
                    dissipated += 2*d*d
                    if team == 0 and rng.random() < d*d*.5:
                        s[i] *= -1
                assert abs(sum(t*t for t in initial)-sum(t*t for t in x)
                           -dissipated-sum(income)) < 1e-10
                for i in range(4):
                    accounts[team][i] += income[i] - (fee if team == 0 else 0)
                    if accounts[team][i] >= cost and dates[team][i] > m:
                        dates[team][i] = turn
            if all(max(row) <= m for row in dates):
                break
        for team in (1, 2, 3):
            for a, b in zip(dates[0], dates[team]):
                scores[team-1][0 if a < b else 1 if b < a else 2 if a <= m else 3] += 1
    print("adaptive wins / rival wins / ties / neither", scores, "defaults", failures)


if __name__ == "__main__":
    exercise()
    fresh()
    for size in (4, 8, 16):
        price(size)
    race()
