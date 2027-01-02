"""Exhaustive plan graph at three probes. Leaves 0 and 1 share and refuse."""
from functools import cache
from itertools import product
from verify_transfer_slots import (
    F, levels, prefix, prior, examples, mix, regimes, UNIT_COST, score22, cost_factor,
)


@cache
def plans(n):
    return (0, 1) + (tuple(product(plans(n-1), repeat=2)) if n else ())


def edits(t):
    if isinstance(t, int):
        yield 1-t
        yield from product((0, 1), repeat=2)
    else:
        a, b = t
        if isinstance(a, int) and isinstance(b, int):
            yield from (0, 1)
        for u in edits(a):
            yield u, b
        for v in edits(b):
            yield a, v


@cache
def response(t, n=0, k=0):
    mass = tuple(prefix(n,k,x) for x in levels)
    if isinstance(t, int):
        return tuple(t*p for p in mass), F(0)
    u, a = response(t[0], n+1, k)
    v, b = response(t[1], n+1, k+1)
    reach = sum(prior[x]*p for x,p in zip(levels,mass))
    return tuple(i+j for i,j in zip(u,v)), reach + a + b


vertices = set(plans(3))
edges = {t: set(edits(t)) & vertices for t in vertices}
assert len(vertices) == 1446 and len(set(plans(2))-set(plans(1))) == 32
assert all(t in edges[u] for t in vertices for u in edges[t])


def component(scores, floor, strict):
    seen, stack = {0}, [0]
    while stack:
        t = stack.pop()
        for u in edges[t] - seen:
            if scores[u] > floor or (not strict and scores[u] == floor):
                seen.add(u)
                stack.append(u)
    return seen


empty = sum(prior[x]*prefix(1,0,x) for x in levels)
assert 0 < empty < F(1,2)
barrier = UNIT_COST*(1+empty)
path = [0, (0,0), ((0,0),0), (((1,0),0),0)]
assert all(b in edges[a] for a,b in zip(path,path[1:]))
print("first empty", float(empty), "barrier", float(barrier))
for matrix in examples:
    M = {xy: mix(w) for xy,w in matrix.items()}
    for label,h in regimes:
        scores = {}
        for t in vertices:
            u, probes = response(t)
            gross = score22(M,h,dict(zip(levels,u)))/cost_factor
            if t in plans(2):
                assert gross <= 0
                if t not in plans(1):
                    assert UNIT_COST*probes >= barrier
            scores[t] = gross - UNIT_COST*probes
        targets = {t for t in vertices if scores[t] > 0}
        print(label, len(targets), [round(float(scores[t]),5) for t in path])
        if label == "linked":
            assert path[-1] in targets
            assert min(scores[t] for t in path) == -barrier
            assert not targets & component(scores,-barrier,True)
            assert targets & component(scores,-barrier,False)
        else:
            assert not targets
