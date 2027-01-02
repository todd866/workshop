"""Exact controls and a continuous allocation contest for ACTION_DRIFT.md."""
from fractions import Fraction as F
from itertools import product
from random import Random
from statistics import median


def credit(x, p):
    return p*min(x) + (1-p)*sum(x)/len(x)


def checks():
    count = 0
    for n in (2, 3, 4):
        for rates in product((1, 2, 4), repeat=n):
            threshold = 1-F(n*min(rates), sum(rates))
            for p in {threshold, (1+threshold)/2, threshold/2}:
                for x in product((1, 2, 3), repeat=n):
                    a = F(sum(u*j for u, j in zip(rates, x)), sum(rates))
                    diff = a-credit(x, p)
                    assert diff == sum((F(u, sum(rates))-(1-p)/n)*(j-min(x))
                                       for u, j in zip(rates, x))
                    if p > threshold:
                        assert (diff > 0) == (min(x) < max(x))
                    if p == threshold:
                        assert diff >= 0
                    if p < threshold and sum(x) == n+1 and x[rates.index(min(rates))] == 2:
                        assert diff < 0
                    count += 1
    for n in range(1, 10):
        assert sum(sum(s)**2 for s in product((-1, 1), repeat=n)) == n*2**n
    # Noise per phase doubles for the fast role. Common action loses.
    assert credit((F(3, 5), F(6, 5)/2), 1) > credit((F(1), F(1, 2)), 1)
    print(count, "allocation cases and 9 tape lengths passed")


def evolve(seed, p):
    rng = Random(seed)
    # Remaining energy 3, rates 1 and 2. Trait is slow role's energy fraction.
    pop = [rng.random() for _ in range(512)]
    for _ in range(300):
        weights = [credit((3*z, 1.5*(1-z)), p) for z in pop]
        children = rng.choices(pop, weights=weights, k=len(pop))
        pop = [1-abs(1-((z+rng.gauss(0, .008)) % 2)) for z in children]
    return median(pop)


if __name__ == "__main__":
    checks()
    for p in (.1, 1/3, .6, 1.):
        runs = [evolve(seed, p) for seed in range(8)]
        print(p, min(runs), median(runs), max(runs))
