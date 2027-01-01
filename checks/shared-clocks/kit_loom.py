"""Exact finite checks for KitLoom. Python 3.11+, with kit_mosaic.py."""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import factorial
from kit_mosaic import brute


def turns(order, mask):
    return tuple(sorted(order, key=lambda j: (mask >> (j-1)) & 1))


def timing():
    orders = list(permutations(range(1, 5)))
    scores = {a: 256 * brute(a) for a in orders}
    assert max(scores.values()) == 131
    kicks = [a ^ b ^ c for a, b, c in product((0, 3), (0, 6), (0, 12))]
    table = []
    for z in range(16):
        trial = [z ^ k for k in kicks]
        assert sorted(trial) == [x for x in range(16) if (z ^ x).bit_count() % 2 == 0]
        for j in range(4):
            assert len({x & ~(1 << j) for x in trial}) == 8
    for order in orders:
        pair = tuple(sum(scores[turns(order, z ^ k)] for k in kicks) for z in (0, 1))
        table.append(pair)
    assert Counter(table) == {(1030, 1028): 2, (1016, 1018): 6,
                              (1034, 1032): 10, (1040, 1042): 6}
    assert list(map(sum, zip(*table))) == [24736, 24736]
    assert all(a+b <= 2082 for a, b in table)
    print("24 orders, 384 masks, 64 three-bit marginals, best fixed score 131/256")
    return table


def margins():
    delta, err = Q(1, 10**10), Q(1, 10**6)
    assert 6 * 2 * 5 * delta * 64 < err
    assert Q(1, 32) - 2 * Q(1, 128) > 5 * delta
    assert Q(1, 64) > Q(1, 128) + 5 * delta
    seed = (1 - 4 * Q(1, 16))**4 * Q(6, factorial(4)) / 2
    assert seed == Q(81, 2048) and Q(1, 2)**5 < seed
    assert (1 - err)**4 >= 1 - 4 * err
    assert 1 + 200000 * (5 * err) == 2
    cost = Q(1415, 4096)
    baseline = Q(1, 2) - cost
    peak = Q(1042, 2048)
    floor = (1-5*err) * (1-4*err) * (baseline+peak) - baseline
    blind = Q(1041, 2048) + err
    assert floor - blind > Q(48, 100000)
    assert 1 - (peak+err-floor)*1024 > Q(992, 1000)
    start = Q(24736, 24*2048)
    assert 5*(start+err-Q(3, 32)) < 6*cost < 5*(floor-Q(3, 32))
    print("Mean success >", floor, "and odd share >", 1-(peak+err-floor)*1024)


def rescue(table):
    fee, beta = Q(1415, 4096), Q(19, 32)
    z = Q(1078766, 10**6)
    def advance(g, x):
        return (g*x-fee/5)/beta
    mean = Q(633, 4096)+Q(24736, 24*2048)
    lo, hi = mean-Q(4, 10**7), mean+Q(4, 10**7)
    retained = Q(2717, 4096)*(1-Q(4, 10**6))
    minimum = lo+Q(81, 2048)*(retained-hi)**2/hi
    assert minimum > Q(6577976, 10**7)
    cut = Q(107876, 10**5)
    assert cut < advance(lo, z) < advance(hi, z) < z-Q(1, 2*10**6)
    assert advance(Q(6577976, 10**7), cut) > cut+Q(1, 10**7)
    # Ideal limit without refresh, jitter or drift. Independent weighted update.
    weights = [633+2*int(w) for pair in table for w in pair]
    g0 = Q(sum(weights), 4096*len(weights))
    g1 = Q(sum(a*a for a in weights), 4096*sum(weights))
    assert g0 == mean and g1 > minimum
    assert advance(g1, advance(g0, z)) > z
    # A symmetric two-state control for the log-convexity calculation.
    v = [Q(1), Q(1)]
    mass = []
    for _ in range(4):
        mass.append(sum(v))
        a, b = v[0], 20*v[1]
        v = [(3*a+2*b)/5, (2*a+3*b)/5]
    assert mass == [2, 21, Q(1283, 5), Q(78729, 25)]
    assert mass[2]**2 <= mass[1]*mass[3]
    print("First loss, later gain, reset loss and two-state moment control")


def finite_grid():
    # Independent check of the moment representation on four phases per seam.
    # Scale half-turn and refresh kernels to integers. L refreshes at 1/8,
    # so K=L² refreshes at 15/64. Ties in this control use seam index.
    states = list(product(range(4), repeat=4))
    f = {o: int(256*brute(o)) for o in permutations(range(1, 5))}
    fitness = {x: 633 + 16*f[tuple(sorted(range(1, 5), key=lambda i: x[i-1]))]
               for x in states}
    def kernel(v, a, b):
        for j in range(3):
            v = {x: v[x]+v[tuple(z ^ 2 if i in (j, j+1) else z
                                for i, z in enumerate(x))] for x in states}
        for j in range(4):
            v = {x: 4*(b-a)*v[x]+a*sum(v[x[:j]+(z,)+x[j+1:]] for z in range(4))
                 for x in states}
        return v
    def scale(v):
        return {x: v[x]*fitness[x] for x in states}
    v = w = dict.fromkeys(states, 1)
    mass = [sum(v.values())]
    for _ in range(12):
        v = kernel(scale(v), 15, 64)
        w = kernel(scale(kernel(w, 1, 8)), 1, 8)
        mass.append(sum(v.values()))
        assert mass[-1]*2048**(len(mass)-1) == sum(w.values())
    assert all(y*y <= x*z for x,y,z in zip(mass, mass[1:], mass[2:]))
    print("256-state refresh control, 12 moment identities and 11 growth comparisons")


if __name__ == "__main__":
    rescue(timing())
    margins()
    finite_grid()
