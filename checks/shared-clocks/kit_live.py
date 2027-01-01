"""Exact checks for KIT_LIVE.md. Python 3.10+ with kit_graft.py alongside."""
from fractions import Fraction as Q
from functools import cache
from itertools import product, permutations

from kit_graft import LIVE, run

if not __debug__:
    raise RuntimeError("Enable assertions")

Y, E = 5, 7
RULES = range(8)
T = Q(4, 5)
DEN = 10**24


def det(m):
    a, b, c = m
    return (a[0]*(b[1]*c[2] - b[2]*c[1]) - a[1]*(b[0]*c[2] - b[2]*c[0])
            + a[2]*(b[0]*c[1] - b[1]*c[0]))


@cache
def pay(x, y, t=T, other=False):
    """Left port's mean receipt on the last packet, by an exact 3-state solve."""
    matrix, gain = [], []
    for d in range(3):  # left minus right mod 3
        row = [Q(j == d) for j in range(3)]
        claim = [i for i, g in enumerate((x, y)) if g & (1 << ((1-2*i)*d % 3))]
        power = Q(1) if d == 0 else Q(1, 4)
        if other:
            power = 1-power
        for i in claim:
            row[(d+1-2*i) % 3] -= t/len(claim)
        matrix.append(row)
        gain.append((1-t)*power*(0 in claim)/max(1, len(claim)))
    den = det(matrix)
    assert den > 0
    sol = [det([[gain[h] if j == i else a for j, a in enumerate(row)]
                for h, row in enumerate(matrix)])/den for i in range(3)]
    assert all(0 <= v <= 1 for v in sol)
    assert all(sum(a*b for a, b in zip(row, sol)) == g for row, g in zip(matrix, gain))
    return sum(sol)/3


@cache
def short_pay(x, y, t):
    """Stop after one packet with probability 1-t, otherwise exactly two."""
    values = [Q(0)]*3
    for cont in (Q(0), t):
        nxt = []
        for d in range(3):
            l = bool(x & (1 << d))
            r = bool(y & (1 << (-d % 3)))
            power = Q(1) if not d else Q(1, 4)
            won = ((1-cont)*power + cont*values[(d+1) % 3]) if l else Q(0)
            lost = cont*values[(d-1) % 3] if r else Q(0)
            nxt.append((won+lost)/max(1, l+r))
        values = nxt
    return sum(values)/3


def table(x, y, t=T, other=False, cap=False):
    assert not (cap and other)
    return tuple(short_pay(i, j, t) if cap else pay(i, j, t, other)
                 for i, j in ((x,x), (x,y), (y,x), (y,y)))


def drift(tab, u):
    a, b, c, d = tab
    return (1+2*u)*(a-d) + b-c


def scores(tab, i, j, u):
    """Twice the weight at one boundary. i mutants, j residents."""
    a, b, c, d = tab
    if i == 1:
        return 2*b, (1-u)*(c+d) + 2*u*d
    if j == 1:
        return (1-u)*(a+b) + 2*u*a, 2*c
    return a+b+u*(a+b if i == 2 else 2*a), c+d+u*(c+d if j == 2 else 2*d)


def fixation(tab, n, u):
    ratios = []
    for i in (1, 2, 3, n-2, n-1):
        up, down = scores(tab, i, n-i, u)
        assert up > 0 and down > 0
        ratios.append(down/up)
    x, y, z, v, w = ratios
    m = n-5
    geom = (1-z**m)/(1-z) if z != 1 else m
    return 1/(1+x+x*y*(geom+z**m*(1+v+v*w)))


def insert(word, i, step, reach):
    n = len(word)
    dest = (i + step*reach) % n
    middle = (i + step) % n
    out = list(word)
    out[dest] = word[middle] if reach == 2 else word[i]
    out[middle] = word[i]
    return out


def direct(i, j, reach):
    """Count donors on explicit rings. One column per payoff entry."""
    n = i+j
    word = [1]*i+[0]*j
    counts = [[0]*4 for _ in range(2)]
    for site, step in product(range(n), (-1, 1)):
        after = insert(word, site, step, reach)
        assert sum(a != b for a, b in zip(after, after[1:]+after[:1])) <= 2
        change = sum(after)-i
        assert change == word[site]-word[(site+step*reach) % n]
        if change:
            for peer in (-1, 1):
                col = 2*(1-word[site]) + 1-word[(site+peer) % n]
                counts[change < 0][col] += 1
    return counts


def check_geometry():
    for n in range(6, 20):
        for reach in (1, 2):
            for i in range(1, n):
                cols = direct(i, n-i, reach)
                for k in range(4):
                    tab = tuple(int(j == k) for j in range(4))
                    assert tuple(row[k] for row in cols) == tuple(
                        2*v for v in scores(tab, i, n-i, reach-1))
            # Cross-check the closed formula with a separate path recursion.
            for a, b in product(range(1, 8), repeat=2):
                if a == b:
                    continue
                tab = table(a, b)
                h = Q(1)
                for i in reversed(range(1, n)):
                    up, down = scores(tab, i, n-i, reach-1)
                    h = 1+h*down/up
                assert fixation(tab, n, reach-1) == 1/h


def chance(x, y, n, u, t, cap=False):
    assert x != y and n >= 6 and 0 <= u <= 1
    if x == 0 or y == 0:
        _, b, c, _ = table(max(x,y), 0, t, cap=cap)
        assert b > 0 and c == 0
        return Q(x != 0)
    return fixation(table(x, y, t, cap=cap), n, u)


def lower_table(n, u, t, cap):
    # Floor off-diagonals. Subtract ceilings on the diagonal.
    rows = []
    for y in RULES:
        row = [0]*8
        row[y] = DEN
        for h in (1, 2, 4):
            x = y ^ h
            p = chance(x, y, n, u, t, cap)/3
            assert 0 <= p <= Q(1, 3)
            row[x] = DEN*p // 1
            row[y] -= -((-DEN*p) // 1)
        # Against the silent resident all three neighbours fix surely.
        # Three separately rounded 1/3 ceilings can overshoot by two.
        if y == 0:
            assert row[y] == -2
            row[y] = 0
        assert min(row) >= 0 and DEN-3 <= sum(row) <= DEN
        rows.append(row)
    return rows


def lower(n, u, t, target, count, cap=False):
    rows = lower_table(n, u, t, cap)
    v = [DEN*int(i == target) for i in RULES]
    for _ in range(count):
        v = [sum(a*b for a, b in zip(row, v))//DEN for row in rows]
    return min(v)


def enabled(p, i):
    return all((p[i]-p[j % len(p)]) % 3 != 1 for j in (i-1, i+1))


def check_use():
    assert len(LIVE) == 72
    for tri in LIVE:
        ok, _, act = run(tri)
        assert ok and set(act) == {0, 1, 2}
    total = 0
    for n in range(3, 10):
        jams = 0
        for p in product(range(3), repeat=n):
            moves = [i for i in range(n) if enabled(p, i)]
            if not moves:
                jams += 1
                assert len({(p[i]-p[i-1]) % 3 for i in range(n)}) == 1
            for i in moves:
                q = list(p)
                q[i] = (q[i]+1) % 3
                assert any(enabled(q, j) for j in range(n))
                q[i] = (q[i]-1) % 3
                assert tuple(q) == p
                total += 1
        assert jams == (6 if n % 3 == 0 else 0)
    for n in range(3, 8):
        orders = set()
        for perm in permutations(range(n)):
            p = [0]*n
            for i in perm:
                assert enabled(p, i)
                p[i] += 1
            orders.add(tuple(perm.index(i) < perm.index((i-1) % n) for i in range(n)))
        assert len(orders) == 2**n-2
    print("legal ring moves checked", total, "all 72 operating triangles")


def check_selection():
    assert table(Y, E) == (Q(11,36), Q(41,168), Q(55,168), Q(1,4))
    assert all(drift(table(Y, x), 1) > 0 for x in RULES if x != Y)
    assert all(drift(table(E, x), 0) > 0 for x in RULES if x != E)
    assert drift(table(Y, E, other=True), 1) == -Q(5,12)
    for i in range(100):
        t = Q(i,100)
        a, b, c, d = table(Y, E, t)
        assert a == Q(1,4)+t/(8*(1+t)) and d == Q(1,4)
        assert b == d-(1-t)/(12*(2+t)) and c == b+Q(1,12)
        assert b < d and a < c
        for u in (0, Q(1,4), Q(1,2), 1):
            assert (drift((a,b,c,d), u) > 0) == ((1+6*u)*t > 2)
            up, down = scores((a,b,c,d), 1, 8, u)
            assert up < down

    n = 4096
    for x, y, u, digits, lo, hi in (
        (Y, E, 1, 8, 6246339, 6246340),
        (E, Y, 1, 137, 2861, 2862),
        (Y, E, 0, 93, 8724, 8725),
        (E, Y, 0, 8, 5420817, 5420818),
    ):
        p = chance(x, y, n, u, T)
        assert lo < 10**digits*p < hi
        print("single founder", x, "in", y, "reach", u+1, "bounds", lo, hi, "x10^-", digits)
    for u, t, target, threshold in (
        (1, T, Y, 999999999000000000000000),
        (0, T, E, 999999980000000000000000),
        (1, Q(0), E, 990000000000000000000000),
    ):
        bound = lower(n, u, t, target, 1000)
        print("u, continuation, target, guaranteed numerator / 10^24", u, t, target, bound)
        assert bound > threshold
    half = Q(1, 2)
    assert table(Y, E, half, cap=True) == (Q(5,16), Q(23,96), Q(31,96), Q(1,4))
    for u, target, cut in ((1, Y, 9999999999), (0, E, 9999980000)):
        bound = lower(n, u, half, target, 1000, cap=True)
        print("one or two packets, u, target, lower numerator / 10^24", u, target, bound)
        assert bound > cut*10**14


if __name__ == "__main__":
    check_geometry()
    check_use()
    check_selection()
    print("OK. All eight local rules, exact work and two replacement distances.")
