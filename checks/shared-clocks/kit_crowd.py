"""Exact finite controls for KIT_CROWD.md. Standard library, Python >=3.10."""
from fractions import Fraction as F
from functools import cache
from itertools import product

import kit_echo as engine
import kit_current as carrier

if not __debug__:
    raise RuntimeError("enable assertions")


def code(s):
    return 81 if s == 1 else 145


def flip(w, i):
    return w[:i] + (-w[i],) + w[i+1:]


@cache
def transitions(w):
    # Ticket calculation from the two port outputs rather than the wall table.
    n = len(w)
    wealth = [engine.work(code(w[i-1]), code(w[i]), code(w[(i+1) % n]))
              for i in range(n)]
    rates = []
    for i, s in enumerate(w):
        j = (i+1) % n
        left = 36 + wealth[i-1] - wealth[j]
        r = (s != w[i-1])*left + (s != w[j])*(72-left)
        assert r % 6 == 0
        rates.append((r // 6, flip(w, i)))
    return rates


@cache
def measures(w):
    n = len(w)
    wall = [int(s != w[i-1]) for i, s in enumerate(w)]
    singles = [s for i, s in enumerate(w) if wall[i] and wall[(i+1) % n]]
    diff = [sum(w[i-d] != s for i, s in enumerate(w)) for d in range(n)]
    charge = 9*sum(w) + 3*sum(singles)
    return (sum(wall), len(singles), charge, sum(singles), sum(diff),
            sum(d*(n-d)*v for d, v in enumerate(diff)))


def identities(w):
    n = len(w)
    walls, a, z, lone, D, H = measures(w)
    r = transitions(w)
    drift = [sum(u*(measures(y)[i]-x) for u, y in r)
             for i, x in enumerate(measures(w))]
    toggle = [sum(measures(y)[i]-x for _, y in r)
              for i, x in enumerate(measures(w))]
    assert drift[0] == -24*a and drift[2] == -132*lone
    assert toggle[0] == 2*n-4*walls and toggle[1] == n-4*a
    g = n*(n*n-1)//6
    assert toggle[4] == 2*n*(n-1)-4*D and toggle[5] == 2*n*g-4*H
    base = [5*((w[i-1] != s)+(s != w[(i+1) % n])) for i, s in enumerate(w)]
    err = sum(abs(u-b) for (u, _), b in zip(r, base))
    assert 6*err <= drift[1]+48*a
    assert abs(drift[4]+20*walls) <= 2*(n-1)*err
    assert abs(drift[5]+20*D) <= 2*g*err
    # Individual motor drift is at most one in magnitude.
    lanes, scale = carrier.rates("".join("+" if s == 1 else "-" for s in w))
    assert scale == 1
    for j in range(n):
        bias = lanes[j][0]-lanes[j-1][1]
        assert abs(bias) <= 1 and (walls or bias == w[0])


@cache
def rep(w):
    return min(x[i:]+x[:i] for x in (w, w[::-1]) for i in range(len(w)))


def solve(matrix):
    # Two simultaneous right sides by exact Gauss elimination.
    n = len(matrix)
    for i, row in enumerate(matrix):
        p = row[i]
        assert p > 0
        for k in range(i, n+2):
            row[k] /= p
        for later in matrix[i+1:]:
            a = later[i]
            if a:
                for k in range(i, n+2):
                    later[k] -= a*row[k]
    for i in reversed(range(n)):
        for j in range(i+1, n):
            for k in (n, n+1):
                matrix[i][k] -= matrix[i][j]*matrix[j][k]
    return [tuple(row[-2:]) for row in matrix]


def excursions(n, mu):
    plus, minus = (1,)*n, (-1,)*n
    states = sorted({rep(w) for w in product((-1, 1), repeat=n)}-{plus, minus})
    idx = {w: i for i, w in enumerate(states)}
    mat = [[F(0)]*(len(idx)+2) for _ in idx]
    for i, w in enumerate(states):
        row = mat[i]
        row[-1] = F(1)
        for r, dest in transitions(w):
            a = F(r, 12)+mu
            row[i] += a
            if dest == minus:
                row[-2] += a
            elif dest != plus:
                row[idx[rep(dest)]] -= a
    sol = dict(zip(states, solve(mat)))
    sol[plus] = (F(0), F(0))
    sol[minus] = (F(1), F(0))
    # Test the unquotiented hitting equations on every mixed word.
    for w in product((-1, 1), repeat=n):
        if w in (minus, plus):
            continue
        q, t = sol[rep(w)]
        dq = dt = F(0)
        for r, dest in transitions(w):
            a = F(r, 12)+mu
            q1, t1 = sol[rep(dest)]
            dq += a*(q1-q)
            dt += a*(t1-t)
        assert dq == 0 and dt == -1
    q, t = sol[rep(flip(plus, 0))]
    extra = n*mu*t
    p = extra/(1+extra)
    x = mu*(n*n-1)
    assert x/(5+4*x) <= p <= F(9, 10)*n*(n-1)*mu
    assert abs(2*(9*n-11)*q-10) <= 49*extra
    if not mu:
        assert q == F(5, 9*n-11)
    return p, n*q, n*q/(1+extra)

def records(n):
    # All 14-step nearest-neighbor histories, with a turn after move 7.
    for path in product((-1, 1), repeat=14):
        tally, balance = [0]*n, [0]*n
        signed = [0]*n
        pos = variation = tracker = ticks = 0
        for j, z in enumerate(path):
            i = (pos if z > 0 else pos-1) % n
            signed[i] += z
            balance[i] += z
            if abs(balance[i]) == 2:
                tally[i] += 1
                balance[i] = 0
            pos += z
            ticks += 1
            # Reference motion has unit speed and then changes sign.
            noise = pos - min(ticks, 14-ticks)
            if abs(noise-tracker) >= 1:
                variation += abs(noise-tracker)
                tracker = noise
            assert all(abs(n*y-pos) <= n for y in signed)
            assert max(abs(2*n*a-ticks) for a in tally) <= 9*variation+16*n
        # A crossing immediately unwound never records a tick.
        if all(path[j] == -path[j+1] for j in range(0, 14, 2)):
            assert sum(tally) == 0
    # Two complete laps in one direction, then two in the other.
    for sign in (-1, 1):
        word = [sign]*(2*n)+[-sign]*(2*n)
        pos = 0
        counter, r = [0]*n, [0]*n
        for z in word:
            i = (pos if z > 0 else pos-1) % n
            r[i] += z
            if abs(r[i]) == 2:
                counter[i] += 1
                r[i] = 0
            pos += z
        assert pos == 0 and set(counter) == {2}


if __name__ == "__main__":
    for n in range(6, 13):
        for w in product((-1, 1), repeat=n):
            identities(w)
    print("8128 full word checks")
    records(6)
    print("16384 full crossing histories and two out-and-back controls")
    print("n mu mixed_fraction n*q physical_reversals_per_mu")
    for n in range(6, 11):
        for mu in (F(0), F(1, 10*n*n), F(1, n*n), F(1, 10)):
            result = excursions(n, mu)
            print(n, mu, *(f"{float(x):.8f}" for x in result[:2]), f"{float(result[2]):.8f}" if mu else "limit")
