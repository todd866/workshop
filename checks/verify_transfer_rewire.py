"""Local edits of nine distinct routes, with common or private turnover."""
from collections import Counter, deque
from fractions import Fraction as Q
from itertools import combinations, permutations
from verify_transfer_network import edges, returns, scores

states = [frozenset(g) for g in combinations(range(12), 9)]
bad = {g: sum(x < 0 for x in returns(g)) for g in states}
targets = [g for g in states if not bad[g]]


def moves(g):
    for i in g:
        for j in range(12):
            if sum(a != b for a, b in zip(edges[i], edges[j])) == 1:
                yield g if j in g else g - {i} | {j}


graph = {g: Counter(moves(g)) for g in states}


def distances(seeds):
    dist = dict.fromkeys(seeds, 0)
    q = deque(seeds)
    while q:
        g = q.popleft()
        for h in graph[g]:
            if h not in dist:
                dist[h] = dist[g]+1
                q.append(h)
    return dist


def share(e):
    weights = {g: 1/(e+(1-2*e)*bad[g]/6) for g in states}
    for g in states:
        for h in graph[g]:
            assert graph[g][h] == graph[h][g]
            assert weights[g]*(6*e+(1-2*e)*bad[g]) == weights[h]*(6*e+(1-2*e)*bad[h])
    return sum(weights[g] for g in targets)/sum(weights.values())


def finite():
    # Relabel all four sources, then verify every grouped transition count.
    maps = [[edges.index((p[i],p[j])) for i,j in edges] for p in permutations(range(4))]
    orbit = {g: min(tuple(sorted(p[i] for i in g)) for p in maps) for g in states}
    rows = {}
    for g in states:
        row = Counter()
        for v in returns(g):
            if v >= 0:
                row[v,orbit[g]] += 36
            else:
                for j,w in graph[g].items():
                    row[v,orbit[j]] += w
        assert sum(row.values()) == 216
        assert rows.setdefault(orbit[g],row) == row
    weights = Counter(orbit.values())
    active = [a for a in rows if bad[frozenset(a)]]
    assert sum(weights[a] for a in active) == 216
    for spare in (21, 84, 225):
        # Counts for success by deadline and for still unabsorbed.
        mass = {(a,spare):weights[a] for a in active}
        hit = 0
        for t in range(512):
            hit *= 216
            nxt = Counter()
            for (a,b),v in mass.items():
                for (d,j),w in rows[a].items():
                    if b+d < 0:
                        continue
                    if bad[frozenset(j)] == 0:
                        hit += v*w
                    else:
                        nxt[j,min(spare,b+d)] += v*w
            mass = nxt
        den = 216**513
        print("extra",spare,"hit",float(Q(hit,den)),"pending",float(Q(sum(mass.values()),den)))


def check():
    assert all(sum(row.values()) == 36 for row in graph.values())
    assert all(sum(x < 0 for x in s) == 3 for s in scores)
    assert len(distances([states[0]])) == 220
    dist = distances(targets)
    print("loss counts", Counter(bad.values()), "steps", Counter(dist.values()))
    print("worst debit", min(min(returns(g)) for g in states))
    for p in [1, 10, 50, 100, 500, 5000]:
        print(p, float(share(Q(p,10000))))
    lo, hi = 0, 500000
    while hi-lo > 1:
        m = (lo+hi)//2
        if share(Q(m,10**6)) > Q(1,2):
            lo = m
        else:
            hi = m
    assert (lo,hi) == (6227,6228)
    assert Counter(bad.values()) == {0:4,1:24,2:120,3:72}
    assert max(dist.values()) == 4 and min(min(returns(g)) for g in states) == -21
    print("majority bracket in ppm", lo, hi)
    finite()


if __name__ == "__main__":
    check()
