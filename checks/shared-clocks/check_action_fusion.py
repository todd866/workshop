"""Exact charge sectors and selection controls. Run with Python 3.10+."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product


def moves(q, x):
    for i, j in permutations(range(len(q)), 2):
        if 2*q[i] != q[j]:
            continue
        y = list(x)
        if (x[i], x[j]) == (2, 0):
            y[i], y[j] = 0, 1
            yield tuple(y), q[i]
        if (x[i], x[j]) == (0, 1):
            y[i], y[j] = 2, 0
            yield tuple(y), -q[i]


def sectors():
    states = ports = 0
    for size in range(2, 6):
        for q in combinations(range(1, 10), size):
            graph = {x: list(moves(q, x)) for x in product(range(3), repeat=size)}
            states += len(graph)
            for x, edges in graph.items():
                for y, w in edges:
                    assert (x, -w) in graph[y]
                    assert sum(a*(b-c) for a,b,c in zip(q,x,y)) == 0
            for i, j in permutations(range(size), 2):
                if 2*q[i] == q[j]:
                    x = tuple(2*int(i == k) for k in range(size))
                    y = tuple(int(j == k) for k in range(size))
                    assert graph[x] == [(y, q[i])] and graph[y] == [(x, -q[i])]
                    assert Q(1, q[i]) == Q(2, 3)*(Q(1, q[i])+Q(1, q[j]))
                    ports += 1
    assert len(list(moves((1,2,4), (2,0,1)))) == 2
    print(states, "states,", ports, "isolated links")


def lottery(c, fee):
    # Each candidate is a separate resonant converter. Lower gap is J*q.
    rows = []
    for q in (1,2,3,5):
        row = []
        for a in range(1, 17):
            action = Q(a, 8)/c
            energy = 2*action*(q*c)
            row.append((120//energy)*max(0, 1-fee/energy))
        rows.append(row)
    total = sum(map(sum, rows))
    return [(sum(row)/total, [v/sum(row) for v in row]) for row in rows]


if __name__ == "__main__":
    sectors()
    for fee in (1, 2):
        baseline = lottery(1, fee)
        for scale in (Q(1,7), 2, 13, 10**6):
            assert lottery(scale, fee) == baseline
        winners = [p.index(max(p))+1 for _, p in baseline]
        assert winners[0] == 8*fee
        print("reset", fee, "winning action indices", winners, "all draws invariant")
