"""Paid reversible event memory, see KIT_TRIT.md. Python 3.10+, no third-party packages."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from subprocess import PIPE, Popen
import sys

from kit_reserve import reserve, price
from kit_scout import BLANK, LOADS, MASKS, attempt, cold, cut_count, edit, outcome, step, swapped

if not __debug__:
    raise RuntimeError("run with assertions enabled")

S = 9*10**28
B = 64*120
ERR = F(1, 10**16)   # per site for one policy or one maximised score
TAGS = tuple(q for q, _ in LOADS)
FREE = (BLANK,)*3
START = [cold((0, a, b)) for a, b in product(range(3), repeat=2)]


def receipts(x, i, work):
    """Correlate the actual amount spent with the sale and the receiving endpoint."""
    y, hole, donor = work
    highs = {}
    for j in ((i-1) % 3, i):
        d, g, _ = x[j]
        if g >= 0 and d == 0 and y[j][1] >= 0:
            other = (2*j+1-i) % 3
            highs[other] = reserve(g)+32-price(g)-6
    assert bool(highs) == (donor is not None)
    if hole is None or not highs:
        return [(y, 40, sum(highs.values()), sum(1 << a for a in highs))]
    bit, total = donor
    (a,), (balance,) = highs.keys(), highs.values()
    assert balance == total
    rows = []
    for charge in range(12, 22):
        if charge > total:
            rows.append((y, 4, total, 1 << a))
        else:
            for mask, w in MASKS:
                sale = edit(y, hole, (y[hole][0], 3*bit ^ mask, None))
                rows.append((sale, w, total-charge, (1 << a) if total > charge else 0))
    return rows


def graphs():
    # Work continues indefinitely on a surviving tree. An empty graph pays nothing.
    states = [(x, FREE) for x in START]
    ids = {s: i for i, s in enumerate(states)}
    post = []
    for x, m in states:
        assert len(states) < 250000
        row, gross = Counter(), 0
        if outcome(x) != "empty":
            for i in range(3):
                ydist = Counter()
                kernel = step(x, m, i, LOADS, TAGS)
                for (y, mark), w in kernel.items():
                    dest = y, FREE if cut_count(y) else mark
                    if dest not in ids:
                        ids[dest] = len(states)
                        states.append(dest)
                    row[ids[dest]] += w
                    ydist[y] += w
                work = attempt(x, i, LOADS)
                if work is not None:
                    physical = Counter()
                    for y, w, amount, recipients in receipts(x, i, work):
                        assert 0 <= amount <= 40 and bool(amount) == bool(recipients)
                        physical[y] += w
                        gross += amount*w
                    assert physical == ydist
            assert sum(row.values()) == 120
        post.append((gross, int(outcome(x) == "tree"), tuple(row.items())))

    # Killed on first refusal. Keep empty targets so purchases on arrival count.
    xs = START.copy()
    index = {x: i for i, x in enumerate(xs)}
    pre, veto = [], [[], [], []]
    for a, x in enumerate(xs):
        assert (x, FREE) in ids
        moves = Counter()
        if outcome(x) != "empty":
            for i in range(3):
                work = attempt(x, i, LOADS)
                if work is None:
                    opened = step(x, FREE, i, LOADS, TAGS)
                    targets = tuple(ids[z] for z in opened)
                    assert len(targets) in (1, 2) and len(set(opened.values())) == 1
                    veto[i].append((a, (x[i-1], x[i]), ids[x, FREE], targets))
                    continue
                for y, w, _, paid in receipts(x, i, work):
                    if y not in index:
                        index[y] = len(xs)
                        xs.append(y)
                    moves[index[y], i, paid] += w
        pre.append([(b, w, i, paid) for (b, i, paid), w in moves.items()])
        assert sum(moves.values()) <= 120
    print("post, pre, vetoes", len(post), len(pre), [len(v) for v in veto])
    return ids, post, pre, veto


def send(proc, *values):
    proc.stdin.write((" ".join(map(str, values))+"\n").encode())


def receive(proc, n):
    proc.stdin.flush()
    data = proc.stdout.read(16*n)
    assert len(data) == 16*n
    return [int.from_bytes(data[i:i+16], "little") for i in range(0, len(data), 16)]


def values(proc, post, pre):
    send(proc, len(post), len(pre))
    for g, tree, row in post:
        send(proc, g, tree, len(row), *(x for edge in row for x in edge))
    for row in pre:
        send(proc, len(row), *(x for edge in row for x in edge))
    v = receive(proc, len(post))
    residual = max(abs(64*S*g+63*sum(w*v[y] for y, w in row)-B*v[a])
                   for a, (g, _, row) in enumerate(post))
    assert residual <= 120*S//10**22
    assert max(v) <= 2560*S
    print("value error <=", float(F(residual, 120*S)), "always open", sum(v[:9])/(9*S))
    t = receive(proc, len(post))
    residual = max(abs((B*S if tree else 63*sum(w*t[y] for y, w in row))-B*t[a])
                   for a, (_, tree, row) in enumerate(post))
    assert residual <= 120*S//10**22 and max(t) <= S
    print("tree before closure, always open", sum(t[:9])/(9*S))
    return v, t


def codes(k):
    """One representative for each simultaneous relabelling fixing the installed zero."""
    perms = list(permutations(range(k)))
    for l, r in product(perms, repeat=2):
        if k == 3:
            s = (0, 2, 1)
            renamed = tuple(tuple(s[f[s[j]]] for j in range(3)) for f in (l, r))
            if renamed < (l, r):
                continue
        yield l, r


def commuting(code):
    l, r = code
    return all(l[r[j]] == r[l[j]] for j in range(len(l)))


def visits(proc, pre, i, code):
    """Fixed-point residual in the sum norm, including all rounding in the proposer."""
    l, r = code
    k = len(l)
    stride = k+1
    f = [tuple(range(k))]*3
    f[i-1], f[(i+1) % 3] = l, r
    send(proc, i, k, *(x for perm in f for x in perm))
    z = receive(proc, stride*len(pre))
    res = [-B*t for t in z]
    for a in range(9):
        res[a*stride+k] += B*(S//9)
    paid_count = 0
    for a, row in enumerate(pre):
        base = stride*a
        for dest, w, actor, mask in row:
            paid = (mask >> i) & 1
            j = stride*dest
            if paid:
                paid_count += w*z[base+k]
            res[j+(0 if paid else k)] += 63*w*z[base+k]
            for key, y in enumerate(f[actor]):
                res[j+y] += 63*w*z[base+key]
    error = sum(map(abs, res))
    assert error <= 120*S//10**19, (i, code, error/(120*S))
    assert sum(z) <= 64*S
    return z, F(paid_count, 120*S), F(error, 120*S)


def advantages(v, veto):
    # Options are skip and each allowed opening. Units 1/(2 S).
    out = []
    for a, view, skip, opened in veto:
        normal = sum(v[t] for t in opened)*(2//len(opened))
        out.append((a, view, tuple(2*v[t]-normal for t in (skip, *opened))))
    return out


def score(rows, z, k, mode, check, fallback=None):
    table = {}
    raw = []
    for (a, view, gains), (b, view2, event) in zip(rows, check, strict=True):
        assert (a, view) == (b, view2)
        for symbol in range(k+1):
            mass = z[(k+1)*a+symbol]
            if not mass:
                continue
            key = view, (None if mode == "bare" else symbol)
            raw.append((key, mass, event))
            vals = table.setdefault(key, [0]*len(gains))
            assert len(vals) == len(gains)
            for j, g in enumerate(gains):
                vals[j] += mass*g
    # One third of arrivals propose this site, then 63/64 continuation.
    assert all(max(col) >= 0 for col in table.values())
    policy = {key: col.index(max(col)) for key, col in table.items()}
    factor = F(63, 64*3*2*S*S)
    edits = []
    if fallback is not None:
        effects = Counter()
        for key, mass, gains in raw:
            old = fallback.get((key[0], None), 0)
            effects[key] += mass*(gains[policy[key]]-gains[old])
        for key, col in table.items():
            old = fallback.get((key[0], None), 0)
            delta = max(col)-col[old]
            if delta:
                edits.append((factor*delta, key, old, policy[key], factor*effects[key]))
        edits.sort(key=lambda row: -row[0])
    return (factor*sum(max(col) for col in table.values()),
            factor*sum(mass*gains[policy[key]] for key, mass, gains in raw),
            policy, edits)


def compare(proc, pre, v, t, veto):
    cases = [c for k in (1, 2, 3) for c in codes(k)]
    assert len(cases) == 25 and sum(not commuting(c) for c in cases) == 9
    scores, trees, repairs = {}, {}, {}
    bare, base_tree, costs, seeds, errors = [], [], [], [], []
    for i in range(3):
        rows = advantages(v, veto[i])
        check = advantages(t, veto[i])
        for c in cases:
            k = len(c[0])
            z, n, error = visits(proc, pre, i, c)
            if k == 1:
                no, tb, fallback, _ = score(rows, z, k, "bare", check)
                bare.append(no)
                base_tree.append(tb)
                costs.append(n)
                seeds.append(z[1::2])
            assert n == costs[i] and z[k::k+1] == seeds[i]
            errors.append(error)
            gross, prob, _, edits = score(rows, z, k, "installed", check, fallback)
            assert abs(gross-bare[i]-sum(e[0] for e in edits)) < 2*ERR
            if i == 0:
                repairs[c] = edits
            scores.setdefault(c, []).append(gross)
            trees.setdefault(c, []).append(prob)
        print("checked site", i, "install", float(n), "bare", float(bare[i]))
    print("max mass error", float(max(errors)))
    print("bare total advantage", float(sum(bare)), "expected purchases", float(sum(costs)))
    for name, group in [
            ("marker", [cases[0]]), ("bit", cases[1:5]),
            ("commuting trit", [c for c in cases[5:] if commuting(c)]),
            ("ordered trit", [c for c in cases if not commuting(c)])]:
        shared = max(group, key=lambda c: sum(scores[c]))
        each = [max(scores[c][i] for c in group) for i in range(3)]
        print(name, "shared", shared, float(sum(scores[shared])),
              "best by role", *map(float, each), "total", float(sum(each)))
    print("bare tree change", float(sum(base_tree)))
    focus = ((0, 2, 1), (1, 0, 2))
    chosen = (focus, focus[::-1], ((0, 1, 2), (1, 2, 0)))
    assert all(c in cases for c in chosen)
    assert max(sum(scores[c]) for c in cases if commuting(c)) > (
        max(sum(scores[c]) for c in cases if not commuting(c)) + 6*ERR)
    for i in range(3):
        c = chosen[i]
        assert all(scores[c][i] > scores[o][i]+2*ERR for o in cases if o != c)
        print("best at", i, c, "gain vs bare", float(scores[c][i]-bare[i]),
              "tree change vs bare", float(trees[c][i]-base_tree[i]))
    gains = [scores[c][i]-bare[i] for i, c in enumerate(chosen)]
    change = [trees[c][i]-base_tree[i] for i, c in enumerate(chosen)]
    assert [round(t*10**12) for t in change] == [-3838, 9322, -4448]
    for t, rounded in zip(change, (-3838, 9322, -4448)):
        assert abs(t-F(rounded, 10**12))+2*ERR < F(1, 2*10**12)
    # Check lower and upper brackets with integer/rational arithmetic.
    def bracket(g, n, a, b):
        assert (g-2*ERR)*10**6 > F(a, 100000)*(n+ERR)
        assert (g+2*ERR)*10**6 < F(b, 100000)*(n-ERR)

    for i, (a, b) in enumerate([(222474, 222475), (199780, 199781), (197359, 197360)]):
        bracket(gains[i], costs[i], a, b)
        others = max(scores[c][i] for c in cases if commuting(c))
        assert (others-bare[i]+2*ERR)*10**6 < F(19736, 10000)*(costs[i]-ERR)
    selection(gains, costs, change)
    first_invasion(repairs, costs[0])
    return seeds


def first_invasion(repairs, cost):
    """Allow k exceptions to the fixed bare table. Maximise over every wiring."""
    def benefit(c, k):
        return sum((e[0] for e in repairs[c][:k]), F(0))

    for k in range(1, max(map(len, repairs.values()))+1):
        best = max(repairs, key=lambda c: benefit(c, k))
        if F(14, 15)*(benefit(best, k)-2*ERR) > F(19, 10**7)*(cost+ERR):
            before = max(benefit(c, k-1) for c in repairs)
            assert F(14, 15)*(before+2*ERR) < F(19, 10**7)*(cost-ERR)
            assert k == 8 and best == ((0, 2, 1), (1, 0, 2))
            assert before+2*ERR < F(104628, 10**11)
            assert benefit(best, k)-2*ERR > F(106729, 10**11)
            assert F(51696, 10**5)+ERR < cost < F(51697, 10**5)-ERR
            # A dual certificate covers every set of at most seven changed keys.
            for c, edits in repairs.items():
                tau = edits[k-1][0] if len(edits) >= k else 0
                bound = (k-1)*tau + sum(max(0, e[0]-tau) for e in edits)
                assert bound == benefit(c, k-1) <= before
            assert sum(e[4] for e in repairs[best][:k])+2*ERR < -F(52, 10**10)
            print("minimal exceptions", k, "rule", best, "positive entries", len(repairs[best]))
            print("previous/best", float(before), float(benefit(best, k)),
                  "tree shift", float(sum(e[4] for e in repairs[best][:k])))
            for gain, key, old, new, tree in repairs[best][:k]:
                print("flip", key, old, new, float(gain), float(tree))
            return
    raise AssertionError("no invading rule")


def selection(gains, costs, change):
    """Analytic selection thresholds and an independent eight-composition check."""
    c = F(19, 10**7)
    cuts = [78104, 92656, 94406]
    for g, n, lo in zip(gains, costs, cuts):
        assert (1+2*F(lo, 100000))*(g+2*ERR) < 3*c*(n-ERR)
        assert (1+2*F(lo+1, 100000))*(g-2*ERR) > 3*c*(n+ERR)
    for rho, active in [(F(0), 0), (F(9, 10), 1), (F(94, 100), 2), (F(99, 100), 3)]:
        margins = [(1+2*rho)*g/3-c*n for g, n in zip(gains, costs)]
        assert all(abs(m) > 3*ERR for m in margins)
        assert [m > 0 for m in margins] == [i < active for i in range(3)]
        print("assortment", float(rho), "sites", active, "tree shift", float(sum(change[:active])))
        for enabled in product((0, 1), repeat=3):
            G = sum(a*g for a, g in zip(enabled, gains))
            N = sum(a*n for a, n in zip(enabled, costs))
            for p in (F(1, 13), F(1, 2), F(9, 10)):
                between = within = F(0)
                for z in product((0, 1), repeat=3):
                    j = sum(z)
                    mass = (1-rho)*p**j*(1-p)**(3-j) + rho*({0: 1-p, 3: p}.get(j, 0))
                    group = sum(g*a*b for g, a, b in zip(gains, enabled, z))
                    # The constant baseline drops out of both covariances.
                    w = [group/3-c*n*a*b for n, a, b in zip(costs, enabled, z)]
                    mean = F(j, 3)
                    between += mass*(mean-p)*sum(w)/3
                    within += mass*sum((b-mean)*h for b, h in zip(z, w))/3
                assert between == p*(1-p)*(1+2*rho)*(G-c*N)/9
                assert within == -2*p*(1-p)*(1-rho)*c*N/9
    assert sum(change[:1]) < -2*ERR and sum(change[:2]) > 4*ERR
    assert 6*ERR < sum(change) < sum(change[:2])-10*ERR


def match(ids, v, veto):
    for order in ((0, 2), (2, 0)):
        x = swapped(order)[0]
        idx = ids[x, FREE]
        (_, _, _, (target,)), = [t for t in veto[1] if t[2] == idx]
        print("matched order", order, "opening gain", (v[target]-v[idx])/S)
        if order == (0, 2):
            assert v[target]-v[idx] > 2*S
        else:
            assert v[idx]-v[target] > S//12


def counted(pre, seeds, v, veto):
    """Even a reader of every port count, plus its own count, can use order.

    Hold fixed the exact numbers of accepted moves since installation.
    Integrate over ALL possible prefixes ending in installation at site 0.
    """
    l, r = (0, 2, 1), (1, 0, 2)
    trace = Counter()
    for a, row in enumerate(pre):
        for b, w, actor, mask in row:
            if mask & 1:
                trace[b, 0, 0, 0] += seeds[0][a]*(63*w)//B
    rows = {a: (view, gains) for a, view, gains in advantages(v, veto[0])}
    best = 0
    for depth in range(5):
        assert len(trace) < 2000000
        table = {}
        next_trace = Counter()
        for (a, nl, nr, key), mass in trace.items():
            if not mass:
                continue
            if a in rows:
                view, gains = rows[a]
                col = table.setdefault((nl, nr, view), [[0]*len(gains) for _ in range(3)])
                for j, g in enumerate(gains):
                    col[key][j] += mass*g
            if depth < 4:
                for b, w, actor, _ in pre[a]:
                    symbol = (key, r[key], l[key])[actor]
                    next_trace[b, nl+(actor == 2), nr+(actor == 1), symbol] += mass*(63*w)//B
        for (nl, nr, view), col in table.items():
            gain = sum(map(max, col))-max(map(sum, zip(*col)))
            if not nl or not nr:
                assert gain == 0
            if gain > best:
                best = gain
                witness = nl, nr, depth-nl-nr, view, col
        trace = next_trace
    print("counts plus trit vs counts", float(F(63*best, 64*3*2*S*S)))
    assert F(63*best, 64*3*2*S*S)-2*ERR > F(59, 10**14)
    assert witness[:-1] == (1, 1, 2, ((0, 7, (4, 0)), (0, 7, (0, 1))))
    if best:
        print("witness", witness[:-1], [[g*63/(64*3*2*S*S) for g in row] for row in witness[-1]])


if __name__ == "__main__":
    ids, post, pre, veto = graphs()
    with Popen([sys.argv[1]], stdin=PIPE, stdout=PIPE) as solver:
        v, t = values(solver, post, pre)
        match(ids, v, veto)
        seeds = compare(solver, pre, v, t, veto)
        solver.stdin.close()
        assert solver.wait() == 0
    counted(pre, seeds, v, veto)
