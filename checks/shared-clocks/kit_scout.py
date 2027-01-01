"""Neighbour-only cycle release on rings. Standard library, Python >=3.10.

The step reads a star. Whole-graph checks below the step are assertions,
not inputs. Global indices in this test address arrays, not token labels.
"""
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import product
import subprocess
import sys

from kit_tree import CUT, LOADS, MASKS, attempt, changes, cold, one, outcome

if not __debug__:
    raise RuntimeError("run with assertions enabled")

FREE, ROOT, BODY, HEAD, BACK = range(5)
BLANK = (FREE, 0, 0)


def edit(seq, i, new):
    return seq[:i] + (new,) + seq[i+1:]


def edge(i, direction, n):
    return i if direction == 1 else (i-1) % n


def stops(x, i, loads):
    out = []
    for d in (-1, 1):
        j = edge(i, d, len(x))
        if x[j][1] >= 0 and one(x[j], int(d == -1), loads[j])[0] is None:
            out.append(d)
    return out


def pop(m, i):
    j = (i + m[i][1]) % len(m)
    role, prev, _ = m[j]
    assert role in (ROOT, BODY)
    return edit(edit(m, i, BLANK), j, BLANK if role == ROOT else (BACK, prev, 0))


def step(x, m, i, loads, tags, mutations=True):
    """One site. Positive integer weights total 40 per site."""
    n = len(x)
    role, prev, tag = m[i]
    work = attempt(x, i, loads)
    if work is not None:
        # Work has unconditional priority. A moving head cannot carry on.
        if role in (HEAD, BACK):
            m = pop(m, i)
        y, hole, donor = work
        if hole is None or donor is None:
            return Counter({(y, m): 40})
        bit, surplus = donor
        out = Counter({(y, m): 4*(21-surplus)})
        for mask, count in MASKS if mutations else ((0, 4),):
            slot = (y[hole][0], 3*bit ^ mask, None)
            out[edit(y, hole, slot), m] += count*(surplus-11)
        return out
    if role in (ROOT, BODY):
        return Counter({(x, m): 40})
    if role == BACK:
        return Counter({(x, pop(m, i)): 40})

    out = Counter()
    waits = stops(x, i, loads)
    assert 1 <= len(waits) <= 2
    weight = 40 // len(waits)
    for d in waits:
        j = (i+d) % n
        dest, _, label = m[j]
        if dest == FREE:
            if role == FREE:
                opening = tags[edge(i, d, n)]
                trail = edit(m, i, (ROOT, d, opening))
            else:
                opening = tag
                trail = edit(m, i, (BODY, prev, 0))
            out[x, edit(trail, j, (HEAD, -d, opening))] += weight
        elif role == FREE:
            out[x, m] += weight
        elif dest == ROOT and label == tag:
            # Price parity decides between two arms touching the same head.
            for arm in (prev, d):
                e = edge(i, arm, n)
                out[edit(x, e, (x[e][0], CUT, None)), pop(m, i)] += weight//2
        else:
            out[x, pop(m, i)] += weight
    return out


def audit(x, m, loads, tags):
    n = len(x)
    seen = set()
    for i, (role, _, token) in enumerate(m):
        if role not in (HEAD, BACK):
            continue
        j = i
        while True:
            assert j not in seen
            seen.add(j)
            pred = (j + m[j][1]) % n
            assert m[pred][0] in (BODY, ROOT)
            d = -m[j][1]
            assert x[edge(pred, d, n)][1] != CUT
            if role == HEAD:
                assert d in stops(x, pred, loads)
            if m[pred][0] == ROOT:
                assert pred not in seen
                seen.add(pred)
                assert m[pred][1:] == (d, tags[edge(pred, d, n)])
                if role == HEAD:
                    assert token == m[pred][2]
                break
            j = pred
    assert seen == {j for j, cell in enumerate(m) if cell != BLANK}


def cut_count(x):
    return sum(e[1] == CUT for e in x)


def row(state, loads, mutations, stats):
    x, m = state
    tags = tuple(q for q, _ in loads)
    audit(x, m, loads, tags)
    out = Counter()
    for i in range(3):
        new = step(x, m, i, loads, tags, mutations)
        assert sum(new.values()) == 40 and min(new.values()) > 0
        if m[i][0] == HEAD and attempt(x, i, loads) is not None:
            stats["head moves"] += 1
            assert all(mark[i] == BLANK for _, mark in new)
            pred = (i + m[i][1]) % len(m)
            if any(-m[i][1] not in stops(y, pred, loads) for y, _ in new):
                stats["moves spoiling last arc"] += 1
        for (y, mark), w in new.items():
            audit(y, mark, loads, tags)
            if cut_count(y) != cut_count(x):
                assert cut_count(y) == 1 and cut_count(x) == 0
                assert all(attempt(x, j, loads) is None for j in range(3))
                stats["release branches"] += 1
            # After the first cut there cannot be any further ring.
            # Ignoring control state then preserves every work transition.
            out[y, (BLANK,)*3 if cut_count(y) else mark] += w
    assert sum(out.values()) == 120
    if cut_count(x) or all(cut_count(y) == 0 for y, _ in out):
        physical = Counter()
        for (y, _), w in out.items():
            physical[y] += w
        assert physical == changes(x, loads, mutations, prune=False)
    return out


def graph3(mutations):
    starts = [(cold((0, a, b)), (BLANK,)*3) for a, b in product(range(3), repeat=2)]
    graph = {}
    pred = defaultdict(list)
    todo = deque(starts)
    stats = Counter()
    while todo:
        state = todo.popleft()
        if state in graph:
            continue
        x, m = state
        new = row(state, LOADS, mutations, stats)
        if outcome(x):
            assert all(outcome(y) == outcome(x) for y, _ in new)
            graph[state] = {}
        else:
            graph[state] = new
            for z in new:
                pred[z].append(state)
                if z not in graph:
                    todo.append(z)
        assert len(graph) < 350000
    reaches = set()
    for kind in ("tree", "empty"):
        r = {s for s in graph if outcome(s[0]) == kind}
        todo = deque(r)
        while todo:
            for s in pred[todo.popleft()]:
                if s not in r:
                    r.add(s)
                    todo.append(s)
        if kind == "tree" and not mutations:
            assert not r
        else:
            assert set(starts) <= r
        reaches |= r
    assert reaches == set(graph)
    assert bool(stats["release branches"]) == mutations
    print("mutation", mutations, "states", len(graph), "branches",
          sum(map(len, graph.values())), "physical", len({s[0] for s in graph}), dict(stats))
    return starts, graph

def certificate(starts, graph, program):
    """Check all four integer lower solutions before bounding their common gap."""
    index = dict(zip(graph, range(len(graph))))
    labels = {s: -1 if row else 3 if outcome(s[0]) == "empty" else
              next(i for i, e in enumerate(s[0]) if e[1] == CUT)
              for s, row in graph.items()}
    lines = [str(len(graph))]
    for s, row in graph.items():
        lines.append(f"{labels[s]} {len(row)} " + " ".join(
            f"{index[y]} {w}" for y, w in row.items()))
    raw = subprocess.run([program], input="\n".join(lines)+"\n", text=True,
                         check=True, timeout=60, stdout=subprocess.PIPE).stdout
    vals = [tuple(map(int, line.split())) for line in raw.splitlines()]
    assert len(vals) == len(graph)
    unit = 10**15
    for s, row in graph.items():
        v = vals[index[s]]
        assert len(v) == 4 and min(v) >= 0 and sum(v) <= unit
        for k, score in enumerate(v):
            if row:
                assert 120*score <= sum(w*vals[index[y]][k] for y, w in row.items())
            else:
                assert score == unit*(k == labels[s])
    low = [Fraction(sum(vals[index[x]][k] for x in starts), 9*unit) for k in range(4)]
    gap = 1-sum(low)
    assert 0 <= gap < Fraction(1, 10**9)
    bands = [(3489811833, 3489811835), (3490635073, 3490635075),
             (3596104622, 3596104625), (989423448469, 989423448471),
             (10576551529, 10576551531)]
    for label, p, (left, right) in zip(("cut 0", "cut 1", "cut 2", "empty", "any tree"),
                                       low+[sum(low[:3])], bands):
        assert left <= p*10**12 <= (p+gap)*10**12 <= right
        print(label, "bracket in trillionths", p*10**12//1, -(-(p+gap)*10**12//1))
    assert low[0]+gap < low[1] and low[1]+gap < low[2]
    print("unresolved mass", gap)
    entrances(graph, index, vals, unit)


def entrances(graph, index, vals, unit):
    """Group direct jam entrances by identical physical state, including charges."""
    jams = {s[0] for s in graph if all(attempt(s[0], i, LOADS) is None for i in range(3))}
    incoming = defaultdict(set)
    for s, row in graph.items():
        if s[0] not in jams:
            for z in row:
                if z[0] in jams:
                    incoming[z[0]].add(z[1])
    assert len(incoming) == len(jams) == 553
    for k in (None, 0, 1, 2):
        def limits(x, m):
            v = vals[index[x, m]]
            l = sum(v[:3]) if k is None else v[k]
            return l, l+unit-sum(v)
        def contrast(x, ms):
            a = max(ms, key=lambda m: (limits(x, m)[0], m))
            b = min(ms, key=lambda m: (limits(x, m)[1], m))
            return (limits(x, a)[0]-limits(x, b)[1], x, a, b)
        rows = [contrast(x, ms) for x, ms in incoming.items()]
        gap, x, a, b = max(rows, key=lambda r: r[0])
        print("direct entrances", k, "distinguishable jams", sum(r[0]>0 for r in rows),
              "largest certified difference in scan", gap/unit)
        if k is None:
            assert sum(r[0]>0 for r in rows) >= 355
            assert gap > 498*unit//1000
            extra_attempt(graph, jams, limits, unit)


def extra_attempt(graph, jams, limits, unit):
    tags = tuple(q for q, _ in LOADS)
    best = -1
    for s, row in graph.items():
        x, m = s
        if x in jams or not any(z[0] in jams for z in row):
            continue
        for i in range(3):
            if attempt(x, i, LOADS) is not None:
                continue
            blocked = step(x, m, i, LOADS, tags)
            if len(blocked) != 1:
                continue
            same, alt = next(iter(blocked))
            assert x == same
            if m == alt:
                continue
            for j in range(3):
                if attempt(x, j, LOADS) is None:
                    continue
                before = step(x, m, j, LOADS, tags)
                after = step(x, alt, j, LOADS, tags)
                for (y, mark), w in before.items():
                    if y not in jams:
                        continue
                    new, = [b for (z, b), v in after.items() if z == y and w == v]
                    a, b = limits(y, mark), limits(y, new)
                    contrast = max(b[0]-a[1], a[0]-b[1])
                    if contrast > best:
                        best = contrast
    print("single extra refusal", best/unit)
    assert best > 332*unit//1000
    # Evaluate even before conditioning on the next accepted move.
    x = ((1, 3, (0, 0)), (0, 2, None), (2, -1, None))
    marked = next(iter(step(x, (BLANK,)*3, 1, LOADS, tags)))[1]
    jam = ((1, 3, (0, 0)), (1, 2, None), (1, 2, None))
    bad = edit(jam, 0, (1, CUT, None))
    assert 3228014309000 < limits(bad, (BLANK,)*3)[0]
    assert limits(bad, (BLANK,)*3)[1] < 3228014310000
    assert 667742671436000 < limits(jam, (BLANK,)*3)[0]
    assert limits(jam, (BLANK,)*3)[1] < 667742671437000
    assert limits(jam, marked)[0] > unit - 1000
    assert limits(x, marked)[0]-limits(x, (BLANK,)*3)[1] > 22*unit//1000
    print("before sale", limits(x, (BLANK,)*3), limits(x, marked))
    changes_in_odds = []
    for (x, m), row in graph.items():
        if not row or cut_count(x) or x in jams or m != (BLANK,)*3:
            continue
        a = limits(x, m)
        for i in range(3):
            if len(stops(x, i, LOADS)) != 1:
                continue
            (y, n), = step(x, m, i, LOADS, tags)
            assert x == y
            b = limits(y, n)
            changes_in_odds.append((b[0]-a[1], a[0]-b[1], x, i, a, b))
    assert max(z[0] for z in changes_in_odds) > 11*unit//100
    assert max(z[1] for z in changes_in_odds) > 55*unit//1000
    grouped = defaultdict(list)
    for r in changes_in_odds:
        x, i = r[2:4]
        grouped[i, x[i-1], x[i]].append(r)
    cases = []
    for rows in grouped.values():
        plus = max(rows, key=lambda r: r[0])
        minus = max(rows, key=lambda r: r[1])
        if plus[0] > 0 and minus[1] > 0:
            cases.append((min(plus[0], minus[1]), plus, minus))
    assert len(cases) >= 158 and len(grouped) == 2300
    print("complete incident matches", len(cases), "of", len(grouped))
    pair = [((1, 3, (0, 0)), (0, 6, (2, 0)), (2, 2, split))
            for split in ((2, 0), (1, 1))]
    assert pair[0][:2] == pair[1][:2]
    assert sum(pair[0][2][2]) == sum(pair[1][2][2])
    lower, upper = [], []
    for idx, x in enumerate(pair):
        r, = [r for r in changes_in_odds if r[2:4] == (x, 1)]
        print("split", x[2][-1], "before and after", r[4], r[5], "in units of", unit)
        lower.append(Fraction(r[idx], unit))
        upper.append(Fraction(-r[1-idx], unit))
    a, b = lower
    assert a > Fraction(2755, 100000) and b > Fraction(774, 1000000)
    assert a*b/(a+b) > Fraction(753, 10**6)
    # Full intervals for the threshold under a two-world prior.
    upper_a, upper_b = upper
    assert Fraction(27330, 10**6) < b/(upper_a+b)
    assert upper_b/(a+upper_b) < Fraction(27331, 10**6)
    assert upper_a*upper_b/(upper_a+upper_b) < Fraction(754, 10**6)
    assert swapped((0, 2))[0] == pair[0] and swapped((2, 0))[0] == pair[1]


def swapped(order):
    """Use price 12 and the same ordered copy masks in both histories."""
    phases = [0, 0, 0]
    x, blank = cold(phases), (BLANK,)*3
    masks = deque([2, 0, 2])
    history, logs = [], [[x[0]], [x[1]]]
    tags = tuple(q for q, _ in LOADS)
    for i in (0, 0, 0, *order, 1, 0, 2, 1, 2, 1):
        pre = tuple(phases), x[:2]
        y, hole, donor = attempt(x, i, LOADS)
        if hole is not None and donor is not None:
            bit, credit = donor
            assert credit >= 12 and i != 1
            y = edit(y, hole, (y[hole][0], 3*bit ^ masks.popleft(), None))
        assert (y, blank) in step(x, blank, i, LOADS, tags)
        x = y
        phases[i] = (phases[i]+1) % 3
        for j in (0, 1):
            if x[j] != logs[j][-1]:
                logs[j].append(x[j])
        if i == 1:
            history.append((pre, tuple(phases), x[:2]))
    assert not masks and phases == [2, 0, 0] and len(history) == 3
    assert stops(x, 1, LOADS) == [-1]
    return x, history, logs


def replay():
    """Start from all eager gates. Restrict choices by the desired sale result."""
    m = (BLANK,)*3
    tags = tuple(q for q, _ in LOADS)
    s = cold((0, 1, 0)), m
    for t, i in enumerate((0, 1, 2, 2, 1, 2, 2, 1, 2, 1), 1):
        row = step(*s, i, LOADS, tags)
        if t in (4, 5, 10):
            slot, code = {4: (1, 1), 5: (0, 3), 10: (1, 2)}[t]
            s, = [z for z in row if z[0][slot][1] == code]
        else:
            s, = row
        assert s[1] == m
    x = ((1, 3, (0, 0)), (0, 2, None), (2, -1, None))
    assert s == (x, m)
    alt, = step(*s, 1, LOADS, tags)
    assert alt[0] == x and alt[1] != m
    jam = ((1, 3, (0, 0)), (1, 2, None), (1, 2, None))
    for source in (s, alt):
        row = step(*source, 2, LOADS, tags)
        assert row[jam, source[1]] == 8 and len(row) == 4
        assert all(attempt(jam, i, LOADS) is None for i in range(3))
        # Follow the active scout. Rejected attempts elsewhere are self loops.
        for first in ((0, 1, 2) if source == s else (1,)):
            initial = (jam, m)
            if source == alt:
                initial = (jam, alt[1])
            else:
                initial, = step(*initial, first, LOADS, tags)
            assert initial[1][first][0] == ROOT
            last, = step(*initial, (first-1) % 3, LOADS, tags)
            choices = step(*last, (first-2) % 3, LOADS, tags)
            assert sorted(choices.values()) == [20, 20]
            edges = {next(i for i, a in enumerate(y) if a[1] == CUT) for y, _ in choices}
            assert edges == set(range(3)) - {(first-1) % 3}
    dead = edit(jam, 0, (1, CUT, None)), m
    for i in (1, 1, 1, 1, 2, 2, 2, 2):
        row = step(*dead, i, LOADS, tags)
        dead, = [z for z in row if z[0][1][1] < 0 or i == 1]
    assert outcome(dead[0]) == "empty"
    print("matched 10-move prefix, one refused proposal, identical sale, escape and loss")


def rings(n):
    loads = tuple((q, 1) for q in (2, 3, 5, 7, 11, 13, 17, 19, 23)[:n])
    # Every edge is cold YY. A uniform forward wait needs n divisible by 3.
    assert n % 3 == 0 and len(loads) == n
    x = ((2, 3, None),)*n
    assert all(stops(x, i, loads) == [1] for i in range(n))
    return (x, (BLANK,)*n), loads


def controls():
    state, loads = rings(6)
    tags = tuple(q for q, _ in loads)

    def walk(seq, tags, start=state):
        s = start
        for i in seq:
            s = next(iter(step(*s, i, loads, tags)))
        return s

    # Every site gets an opportunity in this periodic, unproductive schedule.
    seq = (0, 3, 1, 4, 2, 5, 1, 4)
    assert walk(seq, tags) == state
    # Same two length-three trails, but now their opening labels alias.
    wrong = walk(seq[:6], (0,)*6)
    assert [i for i, e in enumerate(wrong[0]) if e[1] == CUT] == [1, 4]
    # Release by a full walk, then pop the remaining marks.
    result = walk((*range(6), 4, 3, 2, 1), tags)
    assert cut_count(result[0]) == 1 and result[1] == (BLANK,)*6

    for n in (3, 6, 9):
        (x, blank), loads = rings(n)
        tags = tuple(q for q, _ in loads)
        seen = set()
        todo = [blank]
        parents = defaultdict(set)
        releases = set()
        while todo:
            m = todo.pop()
            if m in seen:
                continue
            seen.add(m)
            audit(x, m, loads, tags)
            for i in range(n):
                for (y, b), weight in step(x, m, i, loads, tags).items():
                    assert weight in (20, 40)
                    audit(y, b, loads, tags)
                    if y != x:
                        assert cut_count(y) == 1
                        assert all(cell != BLANK for cell in m)
                        releases.add(m)
                    else:
                        parents[b].add(m)
                        if b not in seen:
                            todo.append(b)
        live = set(releases)
        todo = list(live)
        while todo:
            for p in parents[todo.pop()]:
                if p not in live:
                    live.add(p)
                    todo.append(p)
        assert live == seen and len(releases) == n
        print("jammed ring", n, "reachable mark states", len(seen),
              "all can release, closure states", len(releases))


if __name__ == "__main__":
    controls()
    replay()
    assert swapped((0, 2))[1:] == swapped((2, 0))[1:]
    graph3(False)
    starts, graph = graph3(True)
    if len(sys.argv) == 2:
        certificate(starts, graph, sys.argv[1])
