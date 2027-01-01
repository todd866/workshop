"""Independent checks for KitTwine. Python 3.11+, standard library and kit_mosaic."""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb
from kit_mosaic import brute

orders = list(permutations(range(4)))
signs = [(1,) + s for s in product((-1, 1), repeat=3)]
winner = (1, -1, -1, 1)
runner = (1, -1, 1, -1)


def geometry():
    # For every local wiring, count the preimages of every triple exactly
    # on a cyclic grid. Each new contact sees only incident changes.
    m = 7
    for sigma in signs:
        initial = (1, 3, 4, 6)
        hist = [Counter() for _ in initial]
        for a, b, c in product(range(m), repeat=3):
            kick = (a, b - sigma[0]*sigma[1]*a,
                    c - sigma[1]*sigma[2]*b, -sigma[2]*sigma[3]*c)
            assert sum(s*k for s, k in zip(sigma, kick)) == 0
            x = tuple((i+k) % m for i, k in zip(initial, kick))
            for j, counts in enumerate(hist):
                counts[x[:j] + x[j+1:]] += 1
        assert all(len(h) == m**3 and set(h.values()) == {1} for h in hist)
    print(8*m**3, "grid rotations and 32 triple projections")


def density(knots, x):
    # Fourth divided difference of z -> 4 (x-z)_+^3 on five knots.
    # Repeated knots use the corresponding derivative over factorial.
    values = [4*max(x-z, 0)**3 for z in knots]
    for k in range(1, 5):
        row = []
        for i, z in enumerate(knots[:-k]):
            w = knots[i+k]
            if z != w:
                row.append(Q(values[i+1]-values[i], w-z))
            else:
                assert k <= 3 and x != z
                row.append(4*(-1)**k*comb(3,k)*(x-z)**(3-k) if x > z else 0)
        values = row
    return values[0]


def law(sigma, order, h):
    # Sorted uniforms are sums of the first four of five simplex spacings.
    v = [sigma[j] for j in order]
    knots = sorted(sum(v[i:]) for i in range(5))
    return sum(density(knots, h+k) for k in range(knots[0], knots[-1]))


def table():
    counts = {o: 512*brute(tuple(i+1 for i in o)) for o in orders}
    assert sum(counts.values()) == 6184
    # A single uniform tie permutation per trial, versus optimal arbitration.
    assert Q(sum(counts.values()), 24*512) == Q(6184, 12288)
    assert max(counts.values())*24 == 6288 > 6192
    # All knots are integers. Four interior values suffice for cubics.
    for h in map(Q, ('0.05','0.21','0.37','0.5','0.64','0.9')):
        for sigma in signs:
            weights = [law(sigma, o, h) for o in orders]
            assert all(isinstance(w, Q) for w in weights)
            assert min(weights) >= 0 and sum(weights) == 24, (sigma,h,min(weights),sum(weights))
            score = sum(k*q for k, q in zip(counts.values(), weights))
            u = 48*h*(1-h)
            expected = 6192-u if sigma == winner else 6176+u if sigma == runner else 6184
            assert score == expected, (sigma, h, score, expected)
    print("24 tape counts and 1152 exact order densities for 8 wirings")


def margins():
    err = Q(6, 10**7)
    assert 6*2*5*Q(1,10**8) == err
    assert Q(1,8)*2*Q(1,10000) == Q(1,40000) > Q(1,2)**16
    assert (1-Q(1,10**7))**3 >= 1-Q(3,10**7)
    assert 6192-48*Q(1,10000) > Q('6191.995')
    assert 6192-48*Q('.05')*Q('.95') == Q('6189.72')
    b = Q(1,2)-Q('.341')
    low = (1-Q(5,10**6))*(1-Q(3,10**7))*(b+Q('6191.995')/12288-err)-b
    hi = Q(6192,12288)+err
    fresh = Q(6184,12288)+err
    assert 1-(hi-low)*12288/4 > Q('.984')
    assert 1-(hi-low)*12288/Q('2.28') > Q('.972')
    assert low-fresh > Q('.00064')
    assert 5*(fresh-Q(3,32)) < 6*Q('.3413') < 6*Q('.3417') < 5*(low-Q(3,32))
    assert 5*(hi-Q(3,32)) < 6*Q(1415,4096)
    print("Minimum gap", low-fresh, "and old fee defeats every wiring")


if __name__ == '__main__':
    geometry()
    table()
    margins()
