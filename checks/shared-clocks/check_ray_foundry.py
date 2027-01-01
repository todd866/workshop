"""Run with python3 -B check_ray_foundry.py. No packages or external data."""
from fractions import Fraction as Q
from itertools import product
from math import comb, cos, pi
from random import Random

if not __debug__:
    raise RuntimeError("Enable assertions")


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def residual(g, v):
    # n times the velocity after contact, in integer units
    n = len(g)
    r = dot(g, v)
    w = [n*a - b*r for a, b in zip(v, g, strict=True)]
    assert dot(g, w) == 0
    assert dot(w, w) == n*n*dot(v, v)-n*r*r
    return w


def grid(n):
    # Discrete exchangeable law only for checking the moment reduction.
    # The continuous density bound is not applied to this grid.
    inputs = list(product((1, 2), repeat=n))
    a = sum(Q(v[0]*v[1], dot(v, v)) for v in inputs)/len(inputs)
    assert a >= Q(9, 16*n)
    costs = {}
    for g in product((-1, 1), repeat=n):
        loss = 0
        for v in inputs:
            w = residual(g, v)
            loss += 1-Q(dot(w, w), n*n*dot(v, v))
        actual = loss/len(inputs)
        assert actual == (1+a*(sum(g)**2-n))/n
        costs[g] = actual
    minima = 0
    for g, loss in costs.items():
        better = sum(costs[g[:i]+(-s,)+g[i+1:]] < loss for i, s in enumerate(g))
        assert better == (0 if sum(g) == 0 else (n+abs(sum(g)))//2)
        minima += int(better == 0)
    assert minima == comb(n, n//2)
    return len(costs)*len(inputs)


def independent_directions(n):
    # Coupled counterfactuals: flip rates and assignment on the same sites.
    v = [2**i for i in range(n)]
    w = residual([1]*n, v)
    for g in product((-1, 1), repeat=n):
        u = [a*b for a, b in zip(g, v, strict=True)]
        assert residual(g, u) == [a*b for a, b in zip(g, w, strict=True)]
    return 2**n


def storage(w, pilot, route, angles, turns):
    # One repeated leaf retains the same offset.
    x = 0.0
    for t in range(turns):
        val = 1.0
        for j in route:
            val *= ((1+cos(angles[j]+2*pi*t*w[j]/abs(w[pilot])))/2)**2
        x += val/turns
    return x-x*x/2


def fields():
    rng = Random(811)
    n = 40
    for _ in range(256):
        g = rng.choices((-1, 1), k=n)
        v = [rng.choice((-1, 1))*rng.randrange(10000, 20000) for _ in g]
        w = residual([1]*n, v)
        p = rng.randrange(n)
        assert w[p] != 0
        u = residual(g, [a*b for a, b in zip(g, v, strict=True)])
        ang = [rng.uniform(-pi, pi) for _ in g]
        route = rng.choices([j for j in range(n) if j != p], k=rng.randint(1, 7))
        y = storage(w, p, route, ang, 31)
        z = storage(u, p, route, [a*b for a, b in zip(ang, g, strict=True)], 31)
        assert abs(y-z) < 1e-11


def constants():
    n, turns = 40, 4194304
    born = Q(comb(n, n//2), 2**n)
    assert born > Q(1, 8)
    assert Q(40, 39)*(1+4*2) < 10
    assert Q(199, 200)**80 > Q(1, 2)
    local = Q(10, 8*turns)
    assert local+Q(1, 2**40) < Q(1, 2048)
    a = Q(9, 16*n)
    changes = 0
    for t in range(2, n+1, 2):
        for s in range(0, t, 2):
            delta = Q(1, 2000*n)*a*(t*t-s*s)-local
            assert delta > Q(1, 2500000)
            changes += 1
    assert Q(253, 250)**550 > 7*99
    assert Q(1, 1000)+Q(40, 10000)+Q(1, 5000)+Q(1, 4000) == Q(109, 20000)
    for l in (Q(1, 4), Q(27, 100)):
        cost = Q(109, 20000)+Q(1, 2048)
        assert l*Q(9, 64)*Q(9, 50)-cost > Q(1, 3000)
        assert (1-l)*Q(7, 8)*Q(17, 256)-l*Q(17, 128)-cost > Q(1, 3000)
    print("initial balanced fraction", float(born), "imbalance comparisons", changes)
    print("smallest guaranteed gain", float(4*a/(2000*n)-local))


if __name__ == "__main__":
    print("exact contact pairs", sum(map(grid, (4, 6, 8))))
    print("independent-direction controls", independent_directions(12))
    fields()
    print("40-wheel paired storage trials", 256)
    constants()
