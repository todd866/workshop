"""Local reversibility, exact transition probabilities and source costs."""
from fractions import Fraction as Q
from itertools import product, permutations
from math import log

phases = range(5)
addresses = list(permutations(phases, 2))


def kick(i, j, x, bit):
    return ((i if bit else j), int(x == i)) if x in (i, j) else (x, bit)


def transition(p, b):
    result = [Q(0)]*25
    for i, j in addresses:
        for x, y, a, c in product(phases, phases, range(2), range(2)):
            u, v = kick(i, j, x, a), kick(i, j, y, c)
            assert kick(i, j, *u) == (x, a) and kick(i, j, *v) == (y, c)
            prior = (1-b+5*b*(x == y))/25
            result[5*u[0]+v[0]] += prior*(p if a else 1-p)*(p if c else 1-p)/20
    d = ((2*p-1)**2*(2+3*b)+15*b)/20
    assert result == [(1-d+5*d*(x == y))/25 for x, y in product(phases, repeat=2)]
    return d


def clears(b):
    return 12*b-16*b*b > 1 or b >= Q(1, 2)


for p in (Q(1, 2), Q(2, 3), Q(3, 4), Q(7, 8), Q(1)):
    l = (2*p-1)**2
    limit = 2*l/(5-3*l)
    for seed in (Q(0), Q(1, 3), Q(1), limit):
        transition(p, seed)
    b = Q(0)
    if not clears(limit):
        print(p, 'limit', limit, 'never')
        continue
    n = 0
    while not clears(b):
        prev = b
        b = transition(p, b)
        n += 1
    price = sum(float(t)*log(2*float(t)) for t in (p, 1-p) if t)
    print(p, n, float(prev), float(b), float(limit), 'fresh bits', 2*n, 'nats', 2*n*price)
    for level in (0, 5, 10, 20):
        v = float(b)
        for _ in range(level):
            v = .8*v*(6+3*v-4*v*v)/5
        print(level, v, 2*n*3**level)

# One unit buys two fresh inputs and a shared address for a single pair.
# Use at most budget units in an equal-depth tree. Ignore leftover units.
for p in (.75, .875, 1.):
    l = (2*p-1)**2
    for budget in (7, 21, 243, 2187, 19683):
        candidates = []
        depth = 0
        while 3**depth <= budget:
            n = budget//3**depth
            b = 2*l/(5-3*l)*(1-((15+3*l)/20)**n)
            for _ in range(depth):
                b = .8*b*(6+3*b-4*b*b)/5
            candidates.append((b, depth, n))
            depth += 1
        print('budget', p, budget, 'serial', candidates[0][0], 'best', max(candidates))
