"""Follow components after contact failures. No parent has extra children."""
from fractions import Fraction as F
from collections import Counter
from verify_cycle_inheritance import initial, food, cut, odd, types, z


def component(edges):
    reached = {0}
    for _ in range(4):
        for i in range(4):
            pair = {i, (i+1) % 4}
            if edges & (1 << i) and reached & pair:
                reached |= pair
    return sum(1 << i for i in reached)


def masks(s):
    out = Counter()
    for edges in types:
        k = edges.bit_count()
        keep = component(edges)
        assert (keep == 15) == (k >= 3)
        out[keep] += s**k * (1-s)**(4-k)
    assert sum(out.values()) == 1
    assert out[15] == s**4 + 4*(1-s)*s**3
    return out


def update(pop, supply, weights):
    child = [F(0)]*16
    for keep, prob in weights.items():
        donors = Counter()
        for donor in types:
            donors[donor & (15 ^ keep)] += pop[donor]
        for i, x in enumerate(pop):
            # Without a packet all four contacts fail.
            rate = supply[i]*prob + ((1-supply[i]) if keep == 1 else 0)
            for graft, freq in donors.items():
                child[(i & keep) | graft] += x*rate*freq
    assert sum(child) == 1
    return child


for s in (F(0), F(4, 5), F(81, 100), F(9, 10), F(1)):
    weights = masks(s)
    r = weights[15]
    limit = (1-r*(1-z))/(2-r*(2-z))
    pop = initial
    for n in range(9):
        p = sum(pop[i] for i in odd)
        assert p == limit+(F(1, 2)-limit)*(r*(1-z/2))**n
        supply = sum(x*w for x, w in zip(pop, food))
        shuffled = update(pop, [supply]*16, weights)
        pop = update(pop, food, weights)
        assert sum(pop[i]-shuffled[i] for i in odd) == r*z*p*(1-p)
        if n == 0:
            assert shuffled == initial
    print('Contact, bond, limiting coverage class:', s, r, float(limit))
    assert (limit > cut) == (s >= F(81, 100))
