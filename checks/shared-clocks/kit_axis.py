"""Exact checks for KIT_AXIS.md. Python 3.10+, standard library."""
from collections import deque, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

if not __debug__:
    raise RuntimeError("enable assertions")


def distances(n, edges):
    d = [[0 if i == j else n for j in range(n)] for i in range(n)]
    for u, v in edges:
        d[u][v] = d[v][u] = 1
    for k in range(n):
        for i in range(n):
            for j in range(n):
                d[i][j] = min(d[i][j], d[i][k]+d[k][j])
    return d


def acyclic(n, edges):
    pool = set(range(n))
    while pool:
        sinks = pool - {a for a, b in edges if a in pool and b in pool}
        if not sinks:
            return False
        pool -= sinks
    return True


def adjacency(n, edges):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append((b, 1))
        adj[b].append((a, -1))
    return adj


def moves(adj, x):
    # Test edge ownership independently of the distance routine.
    for i, row in enumerate(adj):
        signs = {base * (2*int(x[j] != x[i]) - 1) for j, base in row}
        if len(signs) == 1:
            step, = signs
            yield i, step, x[:i]+(x[i]+step,)+x[i+1:]


def ball(n, edges, width, live):
    adj = adjacency(n, edges)
    root = (0,)*n
    todo = deque([root])
    depth, first = {root: 0}, {root: 0}
    neighbours = {y: j for j, (_, _, y) in enumerate(moves(adj, root))}
    up = sum(1 << neighbours[y] for i, s, y in moves(adj, root) if s == 1)
    down = ((1 << len(neighbours))-1) ^ up
    rim = set()
    while todo:
        x = todo.popleft()
        k = depth[x]
        if live:
            assert k == sum(map(abs, x))
        if k == width+1:
            assert live and (min(x) > 0 or max(x) < 0)
            rim.add(first[x])
            assert first[x] == (up if min(x) > 0 else down)
            continue
        for i, s, y in moves(adj, x):
            if y not in depth:
                depth[y] = k+1
                first[y] = 0
                todo.append(y)
            if depth[y] == k+1:
                first[y] |= (1 << neighbours[y]) if k == 0 else first[x]
    if live:
        assert up and down and rim == {up, down}
    else:
        assert not rim and all(max(map(abs, x)) < n for x in depth)
    return len(depth)


def graphs():
    count = alive = nodes = 0
    for n in (2, 3, 4, 5):
        possible = list(combinations(range(n), 2))
        for p in product((0, 1, -1), repeat=len(possible)):
            edges = [(i, j) if sign == 1 else (j, i)
                     for (i, j), sign in zip(possible, p) if sign]
            d = distances(n, edges)
            if n in d[0]:
                continue
            live = acyclic(n, edges)
            nodes += ball(n, edges, max(map(sum, d)), live)
            count += 1
            alive += int(live)
        print("through", n, "connected orientations", count, "live", alive,
              "frozen cycle", count-alive, "vertices", nodes, flush=True)
    return count, alive, nodes


def solve(rows, rhs):
    # Sparse elimination followed by substitution into every original row.
    a = [dict(row) for row in rows]
    b = [list(v) for v in rhs]
    later = [set() for _ in a]
    for i, row in enumerate(a):
        for j in row:
            if i > j:
                later[j].add(i)
    for j, row in enumerate(a):
        assert row[j] > 0
        diag = row.pop(j)
        for k in row:
            row[k] /= diag
        b[j] = [v/diag for v in b[j]]
        for i in later[j]:
            t = a[i].pop(j)
            for k, c in row.items():
                a[i][k] = a[i].get(k, 0) - t*c
                if i > k:
                    later[k].add(i)
            b[i] = [y-t*x for x, y in zip(b[j], b[i])]
    for i in reversed(range(len(a))):
        for k, t in a[i].items():
            assert k > i
            b[i] = [y-t*x for x, y in zip(b[k], b[i])]
    for i, row in enumerate(rows):
        for m, expected in enumerate(rhs[i]):
            assert sum(c*b[j][m] for j, c in row.items()) == expected
    return b

# Kinetics use integer quarter turns. Coordinates are global site IDs.
seed = (0, 3, 1, 2, 3)
turn = (1, 2, 3, 1, 2)
base_rate = (2, 3, 1, 4, 2)
plus = (4, 4, 1, 1, 1)
minus = (1, 1, 2, 2, 2)


def factor(ids, adj, lo, i, phases):
    phase = [(phases[v] + turn[v]*x) % 4 for x, v in zip(lo, ids)]
    return base_rate[ids[i]]*(2 + sum(1+(1, 0, -1, 0)[(phase[i]-phase[j]) % 4]
                                       for j, _ in adj[i]))


def finite(ids, m, flat=False, phases=seed):
    n = len(ids)
    adj = adjacency(n, [(i, i+1) for i in range(n-1)])
    states = []
    for level in range(-m+1, m):
        for steps in product((0, 1), repeat=n-1):
            x = [level]
            for s in steps:
                x.append(x[-1]+s)
            if x[-1] < m:
                states.append(tuple(x))
    index = {x: i for i, x in enumerate(states)}
    rows, rhs = [], []
    for j, x in enumerate(states):
        row, target = defaultdict(Q), [Q(), Q(), Q()]
        for i, sign, y in moves(adj, x):
            lo = x if sign > 0 else y
            g = 1 if flat else factor(ids, adj, lo, i, phases)
            v = ids[i]
            w = (plus[v] if sign > 0 else minus[v])*g
            row[j] += w
            if y in index:
                row[index[y]] -= w
            else:
                assert max(y) == m or min(y) == -m
                target[0] += w*(max(y) == m)
                for v, z in zip(ids, y):
                    target[1+int(v >= 2)] += w*max(z, 0)
        rows.append(row)
        rhs.append(target)
    sol = solve(rows, rhs)
    assert all(0 < a < 1 and b >= 0 and c >= 0 for a, b, c in sol)
    return sol[index[(0,)*n]], len(states)


def contest(m, flat=False):
    (pa, xa, _), l1 = finite((0, 1), m, flat)
    (pb, _, xb), l2 = finite((2, 3, 4), m, flat)
    (p, ya, yb), l3 = finite(tuple(range(5)), m, flat)
    if m == 12 and not flat:
        assert 0 < pb < Q(1,10**9) and 0 < 1-pa < Q(1,10**9)
        assert 999193 < p*10**6 < 999194
    private = ya-xa-m
    shared = yb-xb
    assert private < 0 < shared
    print("m", m, "flat", flat, "states", (l1, l2, l3), "pA,pB,pAB",
          *[float(x) for x in (pa, pb, p)], flush=True)
    print("A0 B0 A1 B1 private shared threshold scores 2,3,4",
          *[round(float(x), 8) for x in (xa, xb, ya, yb, private, shared,
             -shared/private, *(private+shared/f for f in (2, 3, 4)))], flush=True)
    for f in (1, 2, 3, 4, 5, 6):
        for k in range(1, 8):
            freq = Q(k, 8)
            observed = Q()
            for i in range(f+1):
                fraction = Q(i, f)
                pool = xb + fraction*shared
                connect, stay = ya+pool, m+xa+pool
                observed += comb(f, i)*freq**i*(1-freq)**(f-i)*(
                    fraction*connect - freq*(fraction*connect+(1-fraction)*stay))
            assert observed == freq*(1-freq)*(private+shared/f)
    return private, shared


def five_way(m):
    # The neighbouring labels used by a channel see at most three bits.
    # Leave all kinetic and alphabet choices fixed across treatments.
    from collections import Counter
    totals = [[Q(), Q(), Q()] for _ in range(2)]
    masks = [[Counter() for _ in range(5)] for _ in range(2)]
    baseline = {}
    length = 0
    for bits in product(range(2), repeat=5):
        k = sum(bits) % 2
        phases = tuple((a+b) % 4 for a, b in zip(seed, bits))
        for j in range(5):
            masks[k][j][phases[:j]+phases[j+1:]] += 1
        vals, n = finite(tuple(range(5)), m, phases=phases)
        length += n
        totals[k] = [a+b/16 for a, b in zip(totals[k], vals)]
        for ids, field in (((0, 1), 1), ((2, 3, 4), 2)):
            code = ids, tuple(phases[i] for i in ids)
            if code not in baseline:
                v, n = finite(ids, m, phases=phases)
                length += n
                baseline[code] = v[field]
    assert masks[0] == masks[1] and all(len(c) == 16 for c in masks[0])
    assert len(baseline) == 12
    x = sum(v/4 for (ids, _), v in baseline.items() if len(ids)==2)
    y = sum(v/8 for (ids, _), v in baseline.items() if len(ids)==3)
    prices = [a-x+(b-y)/2 for _, a, b in totals]
    dp, da, db = [v-u for u, v in zip(*totals)]
    assert prices[1]-prices[0] == da+db/2
    print("parity", m, "rows", length, "prices", *[round(float(v), 10) for v in prices],
          "odd-even", *[float(t) for t in (dp, da, db, da+db/2)], flush=True)
    if m == 12:
        assert 11 < dp*10**9 < 12
        assert 13645349 < prices[0]*10**6 < 13645350
        assert 13645652 < prices[1]*10**6 < 13645653
        assert prices[0] < Q(27291, 2000) < prices[1]
        assert 259 < da*10**6 < 260 and 87 < db*10**6 < 88
        assert 303 < (prices[1]-prices[0])*10**6 < 304
    elif m == 6:
        assert -636 < dp*10**9 < -635
        assert 4133540 < prices[0]*10**6 < 4133541
        assert 4133951 < prices[1]*10**6 < 4133952
        assert 410 < (prices[1]-prices[0])*10**6 < 411
    return prices


if __name__ == "__main__":
    a, b = contest(12)
    assert -15050 < 1000*a < -15049 and 33234 < 1000*b < 33235
    u, v = contest(12, True)
    assert (u, v) != (a, b) and u+v/2 > 0 > u+v/3
    five_way(6)
    five_way(12)
    assert graphs() == (55894, 26896, 882146)
