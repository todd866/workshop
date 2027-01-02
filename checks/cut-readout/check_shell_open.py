"""Open-ended size mutation. No primality test during reproduction."""
from collections import Counter
from functools import lru_cache
from math import comb, gcd, isqrt
from random import Random
from statistics import median
from bisect import bisect
from itertools import accumulate


@lru_cache(None)
def offer(k):
    h = 3
    while comb(h+1, 4) < k:
        h += 1
    return max(0, k*(k+1)-2*h)/(1.05+1/k)


def intact(rng, k, i, unit):
    d = 1 if unit else rng.randrange(1, k)
    if i == 10:
        return gcd(k, d) == 1
    x = d
    seen = 1 | (1 << x)
    for _ in range(k-2):
        if rng.randrange(10) >= i:
            d = rng.randrange(1, k)
        x = (x+d) % k
        if seen & (1 << x):
            return False
        seen |= 1 << x
    return True


def run(seed, unit=False, frozen=False, n=256, generations=500):
    rng = Random(seed)
    pop = Counter({(4, 0): n})
    for t in range(generations):
        types = sorted(pop)
        weights = list(accumulate(pop[k, i]*offer(k) for k, i in types))
        if not weights[-1]:
            return Counter()
        out = Counter()
        for _ in range(n):
            while True:
                k, i = types[bisect(weights, rng.random()*weights[-1])]
                if intact(rng, k, i, unit):
                    break
            m = rng.randrange(100)
            if m == 0:
                k += 1
            elif m == 1:
                k = max(2, k-1)
            elif m == 2 and not frozen:
                i = min(10, i+1)
            elif m == 3 and not frozen:
                i = max(0, i-1)
            out[k, i] += 1
        pop = out
    return pop


def prime(k):
    return k >= 2 and all(k % d for d in range(2, isqrt(k)+1))


def main():
    for k in range(3, 101):
        for d in range(1, k):
            assert (gcd(k, d) == 1) == (len({j*d % k for j in range(k)}) == k)
    for name, unit, frozen in [('uniform', False, False), ('unit first', True, False),
                               ('no persistence', False, True)]:
        runs = [run(seed, unit, frozen) for seed in range(16)]
        assert all(sum(r.values()) == 256 for r in runs)
        modes, shares, full = [], [], []
        for pop in runs:
            sizes = Counter()
            for (k, i), count in pop.items():
                sizes[k] += count
            modes.append(max(sorted(sizes), key=sizes.get))
            shares.append(sum(v for k, v in sizes.items() if prime(k))/256)
            full.append(sum(v for (k, i), v in pop.items() if i == 10)/256)
        print(name, modes, 'prime leaders', sum(map(prime, modes)),
              'median prime share', median(shares), 'median full', median(full), flush=True)


if __name__ == "__main__":
    main()
