"""RayFlux. Integer bounds on first return. Standard library, Python 3.10+."""
from fractions import Fraction as Q
from itertools import permutations, product, combinations
from pathlib import Path
import sys

SCALE = 10**6
RANGES = ((999, 1026), (1665, 1685), (2999, 3001))
CASES = (("localNine", 9, 90, 100, True),
         ("pooledNine", 9, 0, 75, False),
         ("ten", 10, 0, 100, False))


def states(m):
    return [(i, j) for i in range(m+1) for j in range(m-i+1)]


def neighbors(u, i, j):
    return (2*u.get((i+1, j), 0)+u.get((i, j+1), 0),
            3*u.get((i-1, j), 0), 3*u.get((i, j-1), 0))


def vertices(m, i, j, left, right):
    for rates in product(*RANGES):
        x, y, z = (a*b for a, b in zip((m-i-j, i, j), rates))
        total = x+y+z
        for r in (left, right):
            yield (99*(r*m*x+(100-r)*(m-i-j)*total),
                   99*(r*m*y+(100-r)*i*total),
                   99*(r*m*z+(100-r)*j*total), 30000*m*total)


def make(m, left, right, lower):
    table = {p: list(vertices(m, *p, left, right)) for p in states(m) if p != (0, 0)}
    u = dict.fromkeys(states(m), 0 if lower else SCALE)
    u[0, 0] = SCALE
    for _ in range(3000):
        v = u.copy()
        for (i, j), edges in table.items():
            a, b, c = neighbors(u, i, j)
            if lower:
                v[i, j] = min((a*x+b*y+c*z)//d for x, y, z, d in edges)
            else:
                v[i, j] = max((a*x+b*y+c*z+d-1)//d for x, y, z, d in edges)
        if u == v:
            break
        u = v
    else:
        raise AssertionError("no integer certificate found")
    for (i, j), edges in table.items():
        a, b, c = neighbors(u, i, j)
        for x, y, z, d in edges:
            gap = a*x+b*y+c*z-u[i, j]*d
            assert gap >= 0 if lower else gap <= 0
    rows = [[u[i, j] for j in range(m+1-i)] for i in range(m+1)]
    return rows, Q(99*(2*u[1, 0]+u[0, 1]), 300*SCALE), len(table)*16


def physical():
    # The mixer off-diagonal terms are in [0,1/81] for unequal rates.
    for row in permutations(range(3)):
        rates = [i+a for i, a in enumerate(row)]
        ties = sum(x == y for x, y in combinations(rates, 2))
        lo, hi = RANGES[{0: 0, 1: 1, 3: 2}[ties]]
        assert Q(lo, 1000) <= 1+Q(2*ties, 3)-Q(1, 1000)
        assert 1+Q(2, 3)*(ties+Q(3-ties, 81))+Q(1, 1000) <= Q(hi, 1000)
    energy = Q(14560, 31)
    full = energy-64
    for m in (9, 10):
        least = full-Q(3*m, 31**2)
        assert Q(11, 125)*least+9-3*Q(1026, 1000) > Q(4158, 100)
        assert Q(11, 125)*full+9-3*(Q(999, 1000)+Q(666, 1000*m)) < Q(4153, 100)
        assert Q(1651, 1000) < Q(239, 125)*least/energy
        assert Q(239, 125)*full/energy < Q(1652, 1000)


def main():
    physical()
    tail = Q(99, 100)**320
    for name, m, left, right, lower in CASES:
        rows, value, count = make(m, left, right, lower)
        text = "def " + name + " : List (List ℕ) := " + str(rows)
        if "--tables" in sys.argv:
            print(text)
            continue
        assert text in Path(__file__).with_name("RayFlux.lean").read_text()
        if lower:
            assert value > Q(633, 1000)
            assert min(min(row) for row in rows) >= 463000
            assert (Q(463, 1000)-tail)/(1-tail) > Q(44, 100)
            g = Q(1651, 2000)
            for price, survive, seed in [(1, Q(4, 100), Q(28, 1000)),
                                         (Q(99, 100), Q(1, 100), Q(7, 1000))]:
                hit = 1-(1-g*price*survive)**2
                assert Q(617, 1000)*hit > survive and Q(44, 100)*hit > seed
            guess = Q(1026, 999)**9*Q(1652, 1651)/Q(617, 1000)/3**9
            assert guess < Q(1, 8192) and guess*2**9 < Q(1, 16)
            assert (value-tail)/(1-tail)*Q(1651, 1000) > Q(101, 100)
        else:
            assert value < Q(605, 1000) and value*Q(1652, 1000) < 1
        print(name, count, "inequalities, discounted first return",
              ">=" if lower else "<=", value, float(value))


if __name__ == "__main__":
    main()
