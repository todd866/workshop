"""Copy all 16 link patterns using packet capture, with no parity test in reproduction."""
from fractions import Fraction as F
from verify_arrival_cycle import arrivals, distribution, reader

types = range(16)
laws = [distribution(arrivals(4, i), F(3, 10)) for i in types]
food = [sum(mass for mask, mass in law.items() if mask) for law in laws]
simple = [sum(3*w/(1+mask.bit_count()) for mask, w in law.items())-1
          for law in laws]
odd = [i for i in types if i.bit_count() % 2]
z = 1-food[0]
cut = (simple[0]-reader)/(simple[0]-simple[1])
limit = z*cut*(1-cut)/((2-z)*cut-(1-z))
assert limit == F(4908410245682813, 51815903924236023)


def step(pop, q, capture=food):
    kids = [F(0)]*16
    for i, x in enumerate(pop):
        amount = x*capture[i]
        kids[i] += amount*(1-q)
        for link in range(4):
            kids[i ^ (1 << link)] += amount*q/4
    total = sum(kids)
    return [x/total for x in kids]


initial = [F(1, 16)]*16
# Paying per attendee rather than once per occupied window gives no selection.
linear = [sum(mask.bit_count()*w for mask, w in law.items()) for law in laws]
assert step(initial, F(1, 20), linear) == initial
for q in [F(0), F(1, 20), limit-F(1, 10000), limit, F(1, 10), F(1, 2)]:
    pop = initial
    first = None
    for n in range(65):
        p = sum(pop[i] for i in odd)
        cheap = sum(v*w for v, w in zip(pop, simple))
        assert (reader > cheap) == (p > cut)
        if p > cut and first is None:
            first = n
        assert first is None or p > cut
        pop = step(pop, q)
        assert sum(pop[i] for i in odd) == (p*(1-q)+(1-p)*(1-z)*q)/(1-(1-p)*z)
    if q >= limit:
        assert first is None
    else:
        assert first is not None
    if q in (0, F(1, 20)):
        assert first == (5 if q == 0 else 6)
    print('Copy error', float(q), 'first crossing within 64 generations', first)
