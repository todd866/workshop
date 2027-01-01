"""Exact certificate for KIT_SPLIT.md. Python 3.10+, no dependencies."""
from ast import literal_eval
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import re

BITS = (0, 1)
WORDS = list(product(BITS, repeat=6))  # y,z,a,b,c,d
T = Q(999, 1000)
R = Q(1, 10000)
S = Q(1, 200)
EPS = Q(1, 10**8)
FLOOR = Q(1, 10**9)
TABLES = {key: literal_eval(rows) for key, rows in re.findall(
    r"^def (t\d+|work) : List Bill := (\[[^\]]+\])",
    Path(__file__).with_name("KitRouting.lean").read_text(), re.M)}
assert set(TABLES) == {"t0", "t2", "t4", "t6", "t8", "t10", "work"}
assert all(len(rows) == 16 and all(len(r) == 4 for r in rows) for rows in TABLES.values())


def scores(table):
    rows = TABLES[table]
    for bits in WORDS:
        chosen = []
        for u, v in product(BITS, repeat=2):
            m = bits[v]
            w = bits[2 + 2*u + m]
            chosen.append(rows[8*u + 4*v + 2*w + m])
        yield tuple(map(sum, zip(*chosen)))


def affine(pay, i, j):
    """Payoff when forcing bit i to one minus payoff forcing zero, column j."""
    mask = 1 << (5-i)
    def diff(n):
        return pay[n | mask][j] - pay[n & ~mask][j]
    base = diff(0)
    coef = [diff(1 << (5-k)) - base for k in range(6)]
    assert coef[i] == 0
    for n, bits in enumerate(WORDS):
        assert diff(n) == base + sum(c*x for c, x in zip(coef, bits))
    return [base] + coef


def gradients(pay):
    # Sender loci use columns C2,H2. Receiver loci use C1,H1.
    return [(affine(pay, i, int(i < 2)), affine(pay, i, 2+int(i < 2)))
            for i in range(6)]


def enclosure(grads, p0, box):
    # Extreme values of G are at p endpoints. At fixed p the six-bit form is affine.
    pairs = []
    for c, h in grads:
        lows, highs = [], []
        for p in (p0, Q(1)):
            a, *b = [(1-p)*x + p*y for x, y in zip(c, h)]
            ends = [(x*u, x*v) for x, (u, v) in zip(b, box)]
            lows.append(a + sum(map(min, ends)))
            highs.append(a + sum(map(max, ends)))
        pairs.append((min(lows), max(highs)))
    return pairs


def region_checks(k, pay):
    g = gradients(pay)
    for c1, c2, h1, h2 in pay:
        assert c2 - 576 >= 31000 and h1+h2-c1-576 >= 6900
        assert c2+2768 < c1 and 81000 <= c1+c2 <= 95000 and h1+h2 <= 74000
        assert 36000 <= min(c1, h1) and max(c1, h1) <= 60000
        assert 22900 <= min(c2, h2) and max(c2, h2) <= 40000
    small, wide, free, full = (0, R), (0, S), (0, 1), (T, 1)
    early = enclosure(g, Q(0), [small, small, free, small, small, small])
    for i, (_, hi) in enumerate(early):
        if i != 2:
            assert 47*hi <= (22900 if i < 2 else 36000), (k, i, hi)
    if k <= 4:
        box = [free, small, free, wide, small, wide]
        low = enclosure(g, T, box)
        assert low[1][1] <= -90 and low[4][1] <= -800 and low[2][0] >= 35, low
        assert low[3][1] <= Q(9, 100) and low[5][1] <= 0, low
        box[2] = full
        send = enclosure(g, T, box)[0][0]
        assert send >= 30, send
        box[0] = full
        final = enclosure(g, T, box)
        assert max(final[3][1], final[5][1]) <= -40, final
        print(k, "min a, min y after a, max b,d after both",
              *map(float, (low[2][0], send, final[3][1], final[5][1])))
    else:
        high = enclosure(g, T, [small, small, free, free, small, free])
        assert max(high[0][1], high[1][1]) <= -30 and high[4][1] <= -40, high
        print(k, "max y,z,c", *[float(high[i][1]) for i in (0, 1, 4)])
    # A low sender's direct incentive before/after the receiver starts taking on silence.
    assert g[2][1][0] == 36
    assert g[0][1][0] < 0
    assert g[0][1][0] + g[0][1][3] == {2:480,4:48,6:-72,8:-372,10:-624}[k]


def unilateral(pay):
    # Compare every sender and receiver pair against all unilateral replacements in AA.
    equilibria = {}
    for z, (_, _, g, h) in enumerate(pay):
        i, j = divmod(z, 16)
        rg = g - max(pay[16*i+r][2] for r in range(16) if r != j)
        sh = h - max(pay[16*s+j][3] for s in range(4) if s != i)
        if rg >= 0 and sh >= 0 and i in (1, 2):
            equilibria[z] = (rg, sh)
    return equilibria


def crosscheck_marginals(pay, p, q):
    # Independent comparison of the affine gradient rule to direct ticket weighting.
    den, num = [Q(0)]*6, [Q(0)]*6
    total = selected = Q(0)
    for word, (c1, c2, h1, h2) in zip(WORDS, pay):
        m = Q(1)
        for bit, x in zip(word, q):
            m *= x if bit else 1-x
        for role, (r1, r2) in zip(product(BITS, repeat=2),
                                   [(3344,576), (c1,c2), (3344,576), (h1,h2)]):
            weight = m * p**sum(role) * (1-p)**(2-sum(role))
            total += weight*(r1+r2)
            selected += weight*(r1*role[0]+r2*role[1])
            for i in range(6):
                own = weight*(r2 if i < 2 else r1)
                den[i] += own
                num[i] += word[i]*own
    assert den[0]+den[2] == total and 0 <= selected <= total
    for i, (c, h) in enumerate(gradients(pay)):
        G = sum(x*((1-p)*a+p*b) for x, a, b in zip([1]+q, c, h))
        assert num[i]/den[i] == q[i]+q[i]*(1-q[i])*p*G/den[i]


def constants():
    assert Q(9,10)**2 * 31000 > 3920+9500
    assert Q(1,2)**2 * 31000 > Q(1,10)*(3920+47500)
    assert Q(1,2)*6900/95000 - EPS/(1-T) >= Q(35,1000)
    assert FLOOR*2**27 >= Q(1,10)
    assert Q(1,10)*Q(11,10)**18 >= Q(1,2)
    assert Q(1,2)*Q(965,1000)**180 <= 1-T and 1+27+18+180 <= 250
    assert 47*EPS*(Q(48,47)**250-1) < R
    assert T*35/60000 >= Q(1,1800) and T*30/40000 >= Q(1,1800)
    assert T*30/40000 >= Q(1,2000) and T*40/60000 >= Q(1,2000)
    assert Q(9,100)/36000 <= Q(1,400000)
    for q in (R, S):
        assert q*(1-q)/2000 >= EPS
    assert S/400000+EPS <= 3*EPS and R+160000*3*EPS < S
    assert 2*EPS*(1+Q(1,1800)) <= (1-T)*(Q(1,1800)-Q(1,2000))
    assert 2**40*FLOOR > 999
    assert T**2*(1-R)**2*(1-S)**2 > Q(98,100)
    assert (1-R)**2 > Q(9998,10000)


def alternate(k, pay):
    """One initially unused receiver entry is on. The sender is still silent."""
    g = gradients(pay)
    assert max(row[3] for row in pay) <= 28984
    small, wide, free, one = (0, R), (0, S), (0, 1), (1-R, 1)
    init = enclosure(g, Q(0), [small, free, wide, one, small, small])
    assert 47*init[0][1] <= 22900 and init[4][1] <= 0 and init[1][0] >= 0, init
    assert max(-init[3][0], init[5][1]) * 47 <= 36000
    for values, top in zip(g[2], (2796, 37)):
        base, *coef = values
        assert base + sum(max(x*a, x*b) for x, (a,b) in zip(
            coef, [small,free,wide,one,small,small])) <= top
    # Outward rounding. P is a lower bound for p, A an upper bound for a.
    scale = 10**15
    def floor(x):
        return Q((x*scale).__floor__(), scale)
    P = A = Q(0)
    for n in range(250):
        A = -floor(-(A*(1+((1-P)*2796+P*37)/36000)+EPS))
        P = floor((1-2*EPS)*(P+P*(1-P)*6900/(3920+95000*P))+FLOOR)
        assert A <= Q(5, 10**6) and 0 <= P <= 1
    assert 250*FLOOR*(1-2*EPS)**250 >= Q(24,10**8)
    start = Q(24, 10**8)
    narrow = (0, Q(1,2000))
    box = [narrow, free, wide, (1-narrow[1], 1), narrow, narrow]
    low = enclosure(g, T, box)
    assert low[1][0] >= 80 and T*80/29000 > Q(27,10000)
    assert T*28984+(1-T)*40000 <= 29000
    assert low[0][1] <= 0 and low[4][1] <= 0
    assert max(-low[3][0], low[5][1])/36000 <= Q(1,50000), low
    assert low[2][1]/36000 <= Q(11,10000)
    assert R + 5000*(EPS+narrow[1]/50000) <= narrow[1]
    f = Q(11,10000)
    assert (Q(5,10**6)+EPS/f)*(1+f)**5000 < S
    assert (1-2*EPS)*(1+Q(27,10000)*Q(19,20)) >= 1+Q(1,400)
    assert start*(1+Q(1,400))**5000 > Q(1,20)
    box[1] = (Q(1,20), 1)
    late = enclosure(g, T, box)
    assert late[2][1] <= -7
    assert max(late[0][1], -late[3][0], late[4][1], late[5][1]) <= -30
    assert T*7/60000 * S*(1-S) > EPS
    assert T*30/60000 * narrow[1]*(1-narrow[1]) > EPS
    assert T*(1-narrow[1])**4*(1-S) > Q(99,100)
    print(k, "alternate: a upper at 250", float(A), "min z, late max a",
          float(low[1][0]), float(late[2][1]))


def main():
    constants()
    for k in range(2, 11, 2):
        pay = list(scores(f"t{k}"))
        region_checks(k, pay)
        if k <= 4:
            alternate(k, pay)
        assert unilateral(pay) == {2:{20:(828,372),40:(852,480)},
                                  4:{20:(648,84),40:(852,48)}}.get(k, {})
        for p, q in [(Q(0), [Q(0)]*6), (T, [Q(i,7) for i in range(1,7)]),
                     (Q(1), list(map(Q, WORDS[40]))), (Q(1,2), [Q(1,2)]*6)]:
            crosscheck_marginals(pay, p, q)
        if k == 4:
            assert pay[20][2:] == (43732,28696) and pay[40][2:] == (43324,28480)
            assert sum(pay[0][2:]) == 71924
            assert max(sum(row[2:]) for row in pay) == 72428
            for j, base, low, cap, gain in [(2,3344,36000,60000,170), (3,576,22900,40000,55)]:
                top, bad = pay[20][j], pay[40][j]
                assert max(row[j] for row in pay) == top
                alt = T*T*(Q(99,100)*top+Q(1,100)*low)
                orig = (1-T)*(base+cap)+Q(49,50)*bad+Q(1,50)*top
                assert alt-orig > gain
                print("site", j-1, "strict income margin", float(alt-orig))
            assert T*T*(71924-Q(49,50)*71804-Q(1,50)*72428)-(1-T)*14000 > 93
        if k == 6:
            assert pay[20][2:] == (43504,28576) and pay[4][2:] == (43312,28612)
    work = list(scores("work"))
    assert work[40][:2] == (2744,2091) and work[8][0] == 2794
    assert min(row[1] for row in work) >= 1741
    assert max(row[0] for row in work[:16]) <= 2794
    assert max(row[1] for row in work[:16]) <= 2054
    assert T*T*(Q(49,50)*2091+Q(1,50)*1741) > 2079
    for u, v in product(BITS, repeat=2):
        for n in (0, 4):
            word = WORDS[n]
            assert word[v] == word[2+2*u+word[v]] == 0
        for n in (20, 40):
            word = WORDS[n]
            assert word[2+2*u+word[v]] == (1-u)*v
    print("320 policies by price, 3840 affine differences, 20 ticket audits passed")


if __name__ == "__main__":
    main()
