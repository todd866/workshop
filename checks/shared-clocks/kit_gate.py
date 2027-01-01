"""Exact selection and control tests for KIT_GATE.md. Python 3.10+, no packages."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import permutations, product

from kit_graft import INDEX, ROT, TRIALS
from kit_yield import CLASS, DEN, DIRECTIONS, traces

if not __debug__:
    raise RuntimeError("Enable assertions")

# C copies, A inverts, F returns a fair sign, B bypasses the hardware.
C, A, F, B = range(4)
SIZES = (4, 4, 16, 1)
GATES = range(4)
EQUAL, UNEQUAL = 0, 1
WEIGHT = (
    (1000000, 951255, 473172, 477577), (996379, 945488, 471510, 468533),
    (310305, 293603, 146801, 143543), (310930, 295407, 147310, 146380),
    (458456, 435258, 217055, 215686), (458456, 435258, 217055, 215686),
    (680241, 644423, 321368, 321079), (680241, 644423, 321368, 321079),
)
U = (10000, 9513, 4732, 4776)
V = (10000, 9473, 4724, 4720)
LOW = (10000, 9453, 4714, 4736)
Z, R = Q(199, 200), Q(99748, 100000)
assert R**2/Z < Q(99997, 100000)


def check_gates():
    bits = tuple(product((0, 1), repeat=2))
    counts = Counter()
    for image in permutations(bits):
        f = dict(zip(bits, image))
        inv = dict(zip(image, bits))
        n = sum(f[x, 0][0] for x in (0, 1))
        counts[(C, F, A)[n]] += 1
        for ref in (0, 1):
            outs = []
            for old, cell in bits:
                d, scrap = f[old ^ ref, cell]
                new = d ^ ref
                dx, recovered_cell = inv[new ^ ref, scrap]
                assert (dx ^ ref, recovered_cell) == (old, cell)
                assert (f[(1-old) ^ (1-ref), cell][0] ^ (1-ref)) == 1-new
                outs.append(new)
            assert sum(outs) == 2   # no bias from a fully random auxiliary bit
    assert [counts[k] for k in (C,A,F)] == list(SIZES[:3])
    print("reversible gates by behaviour", dict(counts), "plus one bypass")


@cache
def contest(a, b, quote, balance, cursor):
    """Expected issued claims by gate and actual cursor. Pay even on failure."""
    eligible = [g for g in (a,b) if balance >= quote + (g != B)]
    ans = Counter()
    for g in eligible:
        p = Q(1, len(eligible))
        ans[g,cursor] += p
        rest = balance - quote - (g != B)
        for key, val in contest(a,b,quote,rest,ROT[cursor]).items():
            ans[key] += p*val
    return ans


@cache
def offers(parent, g, t):
    """g is work in quarter units. One unit contains 252 ticks."""
    out = Counter()
    for other, size in enumerate(SIZES):
        p = Q(99*(other == parent),100) + Q(size,2500)
        for quote in (306,307):
            for key, value in contest(parent,other,quote,63*g,t).items():
                out[key] += value*p/2
    return out


def tickets(g, t, price):
    for _ in range(63*g // price):
        yield t
        t = ROT[t]


def local(reachable):
    win = [Q(128 - TRIALS[t][None],128) for t in INDEX]
    assert set(win) == {Q(1,8), Q(1,16)}
    gaps, actual = set(), set()
    for g,t,quote in product({g for g,_ in reachable},INDEX,(306,307)):
        ds = contest(C,B,quote,63*g,t)
        assert ds == contest(B,C,quote,63*g,t)
        delta = [ds[B,i]-ds[C,i] for i in INDEX]
        assert all(d >= 0 for d in delta)
        gain = sum(d*w for d,w in zip(delta,win))
        gaps.add(gain)
        if (g,t) in reachable:
            actual.add(gain)
        assert gain == (win[t]/64 if (g,quote)==(34,306) else 0)
        assert max(63*g // quote, sum(ds.values())) <= 9
        assert list(tickets(g,t,307)) == list(tickets(g,t,308))
    assert gaps == {0,Q(1,512),Q(1,1024)}
    assert {t for g,t in reachable if g == 34} == {0,1}
    assert actual == {0,Q(1,512)}
    print("extra expected admissions for bypass on reachable accounts", sorted(actual))


def side_laws(cases):
    """Count each newly funded link, keeping joint signs and true cursors."""
    data = {}
    for d in DIRECTIONS:
        law = [Counter() for _ in INDEX]
        for (t,_,_),(end,amounts) in cases[d].items():
            for pair in amounts:
                for i,(start,g) in enumerate(zip(end,pair)):
                    different = int(d[i+1] != d[(i+2)%3])
                    law[t][different,start,g] += 1
        data[d] = law
    for d in DIRECTIONS:
        assert data[d] == data[tuple(-j for j in d)]
    return data


def inputs(law, parent, different, t):
    # Exact weights per four choices of reference endpoint and fresh sign.
    d = (1, (-1 if different else 1))
    for ref in d:
        for old in (1,-1):
            new = (ref, -ref, old, old)[parent]
            for child, count in law[d+(new,)][t].items():
                yield child, Q(count,4*DEN)


def compact(s, i):
    """Independently compute the numerator supplied to Lean, denominator 184320000."""
    agree = ((84,117,105,93), (174,51,54,57), (87,24,27,30), (84,30,27,27))
    oppose = ((81,117,105,93), (168,54,54,54), (84,27,27,27), (81,27,27,27))

    def mix(b,j):
        return (4975*WEIGHT[s-s%2+b][j] +
                sum(n*WEIGHT[2*k+b][j] for k,n in enumerate(SIZES)))

    extra = 158488 if s >= 6 else 1
    a = 64*sum(q*mix(0,j) for j,q in enumerate(agree[i])) + 3*extra*(i==0)*WEIGHT[6][0]
    d = 64*sum(q*mix(1,j) for j,q in enumerate(oppose[i])) + 3*extra*(i==3)*WEIGHT[7][0]
    return 2*a if s == 0 else 2*d if s == 2 else a+d


def rows_and_controls(law):
    # Project after evaluating the exact individual birth cursors.
    rows = {}
    min_slack = 1
    lower, upper, cheap = {}, {}, {}
    for parent, diff, t in product(GATES, range(2), INDEX):
        row = Counter()
        sum_u, sum_v, sum_low = 0,0,0
        for (cd,start,g),prob in inputs(law,parent,diff,t):
            for (gate,child),count in offers(parent,g,start).items():
                row[2*gate+cd,CLASS[child]] += prob * count
            for child in tickets(g,start,308):
                sum_u += prob * U[CLASS[child]]
            for price in (306,307):
                for child in tickets(g,start,price):
                    sum_v += prob * V[CLASS[child]] / 2
                    if price == 306:
                        sum_low += prob * LOW[CLASS[child]]
        key = (2*parent+diff,CLASS[t])
        assert rows.setdefault(key,row) == row
        score = sum(val*WEIGHT[h][i] for (h,i),val in row.items())
        assert score * 184320000 == compact(*key)
        marked = parent == C and diff == EQUAL
        ratio = Z**int(marked) * score / WEIGHT[key[0]][key[1]]
        assert ratio <= R, (key, ratio)
        min_slack = min(min_slack, R-ratio)
        if marked:
            # First floor(g / full price) positions are guaranteed. Each
            # keeps a C with probability 1 - (1/100)(21/25)(1/2).
            kept = sum(val*U[i] for (h,i),val in row.items() if h == 0)
            assert kept == Q(4979,5000)*sum_u
            assert kept >= Q(10005,10000)*U[CLASS[t]]
            lower[CLASS[t]] = DEN*sum_u
        if parent != C:
            # Even give every noncopier the cheaper price for all its children.
            assert sum_v <= Q(9987,10000)*V[CLASS[t]]
        if parent == B:
            upper[CLASS[t]] = 4*DEN*sum_v
            assert sum_low >= Q(10002,10000)*LOW[CLASS[t]]
            cheap[CLASS[t]] = 2*DEN*sum_low
        # Any nonempty link budget buys at least one ticket. Mutation can
        # put a copying gate on that ticket before the next trial.
        assert any(h in (0,1) for h,_ in row)
        if parent == C and diff == UNEQUAL:
            assert any(h == 0 for h,_ in row)
    assert len(rows) == 32 and min_slack > 0
    # Completely redraw the two gates on every new link. Lottery winners
    # at the guaranteed places are uniform, the only extra winner is B.
    # A uniform rule gives an exactly fair sign, even for equal inputs.
    assert SIZES[C] == SIZES[A] and sum(SIZES) == 25
    for diff,t in product(range(2),INDEX):
        redrawn, bypass = Counter(), Counter()
        for h in GATES:
            for side,p in inputs(law,h,diff,t):
                redrawn[side] += SIZES[h]*p
                if h == B:
                    bypass[side] += 25*p
        assert redrawn == bypass
    vec = lambda d: tuple(d[j] for j in range(4))
    assert vec(lower) == (2894049,2752923,1369356,1382106)
    assert vec(upper) == (11503284,10897554,5434518,5429874)
    assert vec(cheap) == (5762838,5447373,2716611,2729121)
    print("rows",len(rows),"minimum strict slack",min_slack,"block bound",R**2/Z)
    print("weighted rows /288, /1152, /576",vec(lower),vec(upper),vec(cheap))
    return rows


if __name__ == "__main__":
    check_gates()
    cases = traces()
    reachable = {(g,t) for data in cases.values() for end,pairs in data.values()
                 for pair in pairs for g,t in zip(pair,end)}
    assert min(reachable)[0] >= 8 and max(reachable)[0] == 44
    local(reachable)
    table = rows_and_controls(side_laws(cases))
    print("OK. 64 full gate-class, sign and cursor cases. 32 projected rows.")
