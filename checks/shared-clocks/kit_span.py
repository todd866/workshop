"""Turn-count certificates for KIT_SPAN.md. Python 3.10+, standard library."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product

from kit_gate import GATES, offers, rows_and_controls, side_laws
from kit_graft import INDEX, LIVE, ROT, WORDS, run, steps
from kit_yield import CLASS, DEN, DIRECTIONS, REPS, SAME, STARTS, traces

if not __debug__:
    raise RuntimeError("Enable assertions")

# Positive test vectors in gate, sign disagreement, cursor-class order.
LOW = (
    1000000, 910488, 452856, 457742, 986186, 895252, 446432, 444714,
    107188, 96968, 48484, 47568, 107406, 97626, 48681, 48489,
    138771, 126040, 62852, 62605, 138771, 126040, 62852, 62605,
    171744, 155646, 77616, 77712, 171744, 155646, 77616, 77712,
)
HIGH = (
    991409, 1000000, 497478, 501105, 978574, 985285, 491381, 486765,
    118846, 119395, 59698, 58116, 119092, 120043, 59865, 59299,
    153178, 154299, 76951, 76223, 153178, 154299, 76951, 76223,
    192694, 193695, 96600, 96236, 192694, 193695, 96600, 96236,
)


def step(t):
    w = WORDS[t]
    return w.count("R") - w.count("L")


def heights(t, a, b):
    left, right = max(0, -step(t)), max(0, step(t))
    new = right + step(a)
    assert new == left - step(b)
    return left, right, new


def check_returns():
    assert len(LIVE) == 72
    for t in INDEX:
        assert step(t) == step(ROT[t])
        assert Q(2)**step(t) == Q(WORDS[t].count("R"), WORDS[t].count("L"))
    for tri in LIVE:
        h = heights(*tri)
        moves = Counter(run(tri)[2])
        assert [moves[i] for i in range(3)] == [2**(x-min(h)) for x in h]


def joint_rows(cases):
    rows = {}
    for g, d, t in product(GATES, range(2), INDEX):
        out = Counter()
        for direction in DIRECTIONS:
            if direction[:2] != (1, (-1)**d):
                continue
            ways = sum((ref, -ref, old, old)[g] == direction[2]
                       for ref in direction[:2] for old in (1, -1))
            if not ways:
                continue
            for (u, a, b), (ends, amounts) in cases[direction].items():
                if u != t:
                    continue
                left, right, new = heights(t, a, b)
                assert (left, right, new) == heights(t, *ends)
                for pair in amounts:
                    for i, (start, work) in enumerate(zip(ends, pair, strict=True)):
                        diff = int(direction[i+1] != direction[(i+2) % 3])
                        shift = min((right, left)[i], new)
                        for (gate, v), num in offers(g, work, start).items():
                            assert step(v) == step(start)
                            out[shift, 2*gate+diff, CLASS[v]] += num*ways/(4*DEN)
        rows[2*g+d, t] = out
    old = rows_and_controls(side_laws(cases))
    assert len(rows) == 64
    for (i, t), row in rows.items():
        assert row == rows[i, REPS[CLASS[t]]]
        collapsed = Counter()
        for (shift, h, k), v in row.items():
            assert abs(shift) <= 1 and v > 0
            collapsed[h, k] += v
        assert collapsed == old[i, CLASS[t]]
    return rows


def check_tail(rows, w, z, r, s):
    assert len(w) == 32 and min(w) > 0
    assert (z < 1 and s == 15) or (1 < z < 2 and s == 19)
    ratios = []
    for (i, t), row in rows.items():
        val = sum(v*z**shift*w[4*h+k] for (shift,h,k), v in row.items())
        ratios.append(val / w[4*i+CLASS[t]])
    assert max(ratios) <= r and r**100 < z**s
    print("tilt", z, "max row ratio", max(ratios), "cap", r, "gap verified", s)


def fixed_budget(cases):
    # Six attempts per LINK. Keep only triangles in the height band [0,2].
    types = [(0,0), (1,0), (2,0), (0,1), (1,1)]
    matrix = ((3,0,0,6,0), (0,3,0,3,6), (0,0,3,0,3),
              (2,2,0,4,0), (0,2,2,0,4))
    w = (115, 144, 42, 100, 75)
    for idx, (base, diff) in enumerate(types):
        for start in INDEX:
            if abs(step(start)) != diff:
                continue
            out = Counter()
            for t in steps(start, 6):
                for u, a, b in cases[SAME]:
                    if t != u:
                        continue
                    left, right, new = heights(t, a, b)
                    if 0 <= base + new <= 2:
                        for old in (left, right):
                            key = base + min(old, new), abs(new-old)
                            assert key in types
                            out[key] += Q(1, len(STARTS))
            assert [8*out[j] for j in types] == list(matrix[idx])
        assert sum(x*y for x,y in zip(matrix[idx], w)) > 8*w[idx]
    print("six-offer control verified for all birth cursors, range 1:2:4")


if __name__ == "__main__":
    check_returns()
    cases = traces()
    rows = joint_rows(cases)
    check_tail(rows, LOW, Q(9,10), Q(9842,10000), 15)
    check_tail(rows, HIGH, Q(23,20), Q(102688,100000), 19)
    fixed_budget(cases)
    print("OK. 72 returns, 64 raw rows at each tilt and bounded-band control.")
