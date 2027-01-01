"""Paid occupancy feedback. Exact checks except the illustrative trajectory."""
from collections import defaultdict
from contextlib import redirect_stdout
from fractions import Fraction as F
from io import StringIO
from itertools import combinations_with_replacement
from pathlib import Path
import re

with redirect_stdout(StringIO()):
    import clock_ray_patch as patch

race = patch.race
s = race.source
types = "BHSR"
# Slow-time units of 1/100000. Keys are installation prices in thousandths.
boxes = {
    160: [(40636, 40643), (110227, 110241)],
    161: [(40950, 40957), (111492, 111506)],
    169: [(43497, 43504), (122232, 122247)],
    236: [(50634, 50727), (113754, 114088), (325677, 329844)],
    237: [(50832, 50926), (114503, 114840), (335450, 340075)],
    245: [(52435, 52533), (120701, 121071), (507688, 537961)],
}


def exponential(t):
    lo, hi = race.exp_bounds(F(t, 800000))
    return lo**8, hi**8


for price, box in boxes.items():
    args = (F(1, 2), s.H, True) if price >= 200 else (F(1), (s.I, s.I), False)
    rows = s.births(F(price, 1000), *args)
    assert len(rows) == len(box)
    for (a, b), (l, r) in zip(rows, box):
        assert exponential(r)[1] < a <= b < exponential(l)[0]


def order(a, b, fee):
    schedule = []
    for who, kind in zip("AB", (a, b)):
        price = (236 if kind in "HR" else 160) + (fee if kind in "SR" else 0)
        schedule.extend((l, r+100, who) for l, r in boxes[price])
    schedule.sort()
    if a != b:
        assert all(x[1] < y[0] for x, y in zip(schedule, schedule[1:]))
    else:
        # An identical pair's interior order can vary. Only total occupancy
        # enters its diagonal. Check all within-round permutations separately.
        assert all(schedule[k-1][1] < schedule[k][0] for k in range(2, len(schedule), 2))
    return "".join(row[2] for row in schedule)


def local_law(sequence, rates):
    # Blind backup picks ANOTHER unpaid target, with no vacancy query.
    # Only the occupied bit for the first probe is available to the device.
    states = {((0, 0), (0, 0)): F(1)}
    for letter in sequence:
        k = "AB".index(letter)
        nxt = defaultdict(F)
        for (paid, wins), mass in states.items():
            busy = paid[0] | paid[1]
            if busy == 7:
                nxt[paid, wins] += mass
                continue
            choices = [d for d in (1, 2, 4) if not d & paid[k]]
            for d in choices:
                v = rates[k] if busy & d else F(0)
                options = [(d, 1-v)]
                if v:
                    other = [u for u in choices if u != d]
                    assert other and all(not (busy & u) for u in other)
                    options.extend((u, v/len(other)) for u in other)
                for dest, w in options:
                    if not w:
                        continue
                    p, count = list(paid), list(wins)
                    p[k] |= dest
                    count[k] += int(not (busy & dest))
                    nxt[tuple(p), tuple(count)] += mass*w/len(choices)
        states = nxt
    law = defaultdict(F)
    for (_, wins), mass in states.items():
        law[wins] += mass
    assert sum(law.values()) == 1
    return law


def raw(fee, response):
    payoff = {}
    for a, b in combinations_with_replacement(types, 2):
        seq = order(a, b, fee)
        rates = [response if t in "SR" else F(0) for t in (a, b)]
        law = local_law(seq, rates)
        assert law == patch.routes(seq, *rates)
        av = [sum(pair[k]*w for pair, w in law.items()) for k in (0, 1)]
        if a == b:
            # Same type. Count pooled descendants and average per founder.
            for mask in range(2**(len(seq)//2)):
                perm = "".join("BA" if mask >> k & 1 else "AB" for k in range(len(seq)//2))
                alt = local_law(perm, rates)
                assert sum(sum(pair)*w for pair, w in alt.items()) == sum(av)
            payoff[a, a] = sum(av)/2
        else:
            payoff[a, b], payoff[b, a] = av
    return payoff


def effective(pay, rho):
    return [[960*(rho*pay[a, a]+(1-rho)*pay[a, b]) for b in types] for a in types]


def reference(cheap):
    # Check the coefficients actually supplied to Lean, rejecting other syntax.
    lean = Path(__file__).with_name("RayToll.lean").read_text()
    expr = lean.split("![", 1)[1].split("]", 1)[0]
    expr = re.sub(r"\(if cheap then (\d+) else (\d+)\)",
                  lambda m: m.group(1 if cheap else 2), expr)
    matrix = []
    for row in expr.split(","):
        terms = row.split("+")
        assert len(terms) == 4
        matrix.append([int(re.fullmatch(r"\s*(\d+)\*p "+str(j)+r"\s*", term)[1])
                       for j, term in enumerate(terms)])
    return matrix


def trace(matrix, target):
    # A numerical illustration only. The asymptotic argument is in Lean.
    x = [1/4]*4
    for n in range(1, 5001):
        weights = [sum(c*f for c, f in zip(row, x)) for row in matrix]
        children = [f*w for f, w in zip(x, weights)]
        x = [z/sum(children) for z in children]
        if x[target] > .99:
            return n
    raise AssertionError("illustrative trajectory did not cross 99 percent")


for fee in (1, 9):
    pay = raw(fee, F(1, 2))
    mat = reference(fee == 1)
    assert effective(pay, F(3, 5)) == mat
    for r in (F(59, 100), F(61, 100)):
        exact = effective(pay, r)
        assert all(abs(x-y) < 4 for a, b in zip(mat, exact) for x, y in zip(a, b))
    # Disable sensing while charging the same fee. Can a rare S invade H?
    sham = effective(raw(fee, F(0)), F(3, 5))
    assert sham[2][1] == (1408 if fee == 1 else 1280)
    assert sham[2][1] < sham[1][1] == 1440
    # Rare S in H. Four possible sensing attempts in SS and two in SH.
    # Five grid values certify these polynomials by interpolation.
    for j in range(5):
        v = F(j, 4)
        q = raw(fee, v)
        assert q["S", "S"] == (3-(1-v)**2*(4+v)/12)/2
        assert q["S", "H"] == ((5 if fee == 1 else 4)+v)/3
        inv = 37*v-6*v**2-3*v**3-(4 if fee == 1 else 20)
        assert effective(q, F(3, 5))[2][1]-1440 == 8*inv
    assert (mat[2][1] > mat[1][1]) == (fee == 1)
    print("fee", fee, "per thousand, rows B H S R")
    for a, row in zip(types, mat):
        print(a, *[str(pay[a, b]) for b in types], "scaled", *row)
    print("first generation over 99 percent", trace(mat, 2 if fee == 1 else 1))
print("Timing, local one-bit fallback, all pairings, Lean coefficients and controls passed")
