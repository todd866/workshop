"""Exhaust small directed multigraphs. Standard library only, assertions on."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import factorial


def states(edges, k, start):
    n = len(edges)
    initial = (start, (0,) * n)
    seen, todo = {initial}, [initial]
    while todo:
        v, x = todo.pop()
        yield v, x
        for i, (a, b) in enumerate(edges):
            for src, dst, step in ((a, b, 1), (b, a, -1)):
                if src == v and 0 <= x[i]+step <= k:
                    new = (dst, x[:i]+(x[i]+step,)+x[i+1:])
                    if new not in seen:
                        seen.add(new)
                        todo.append(new)


def single_cycle(edges):
    nxt = dict(edges)
    n = len(edges)
    if len(nxt) != n:
        return False
    v, visited = 0, set()
    for _ in range(n):
        visited.add(v)
        v = nxt[v]
    return v == 0 and len(visited) == n


def score(edges, k, start, tags=2):
    weighted = mass = 0
    ring = single_cycle(edges)
    for v, x in states(edges, k, start):
        for j in range(len(edges)):
            assert sum(c*((a == j)-(b == j)) for (a, b), c in zip(edges, x)) == (
                (start == j)-(v == j))
        if ring:
            assert max(x)-min(x) <= 1
        copies = tags**sum(x)
        weighted += copies*sum(x)
        mass += copies
    return F(weighted, mass)


def audit(n, k):
    length = n*k
    best = length-1+F(length+1, 2**(length+1)-1)
    graphs = winners = 0
    runner = -1
    for edges in combinations_with_replacement(product(range(n), repeat=2), n):
        graphs += 1
        s = sum(score(edges, k, v) for v in range(n))/n
        if single_cycle(edges):
            assert s == best
            winners += 1
        else:
            assert s <= length-1
            runner = max(runner, s)
    assert winners == factorial(n-1)
    print(n, k, graphs, winners, best, runner)


if __name__ == '__main__':
    for size in (2, 3, 4):
        audit(size, 2)
    # A third site can take its own loop when every site draws a separate carrier.
    # A uniform stationary tagged store then has mean 10/7 at k=2.
    assert 3*score(((0, 0),), 2, 0) == F(30, 7)
    # A tree of binary histories with no holding gives different occupation weights.
    degree = (2, 3, 3, 3, 3, 3, 1)
    move_mean = F(sum(i*2**i*d for i, d in enumerate(degree)),
                  sum(2**i*d for i, d in enumerate(degree)))
    assert move_mean < F(642, 127)
    print('move-only mean at depth six', move_mean)
