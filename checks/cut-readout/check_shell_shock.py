"""Size shocks in the open ring contest. Standard library, Python 3.12."""
from bisect import bisect
from collections import Counter
from itertools import accumulate
from random import Random
from statistics import median
from check_shell_open import offer, intact


def run(seed, q, mode, start=(4, 0), generations=500, n=256):
    rng = Random(seed)
    weather = Random(10000+seed)
    pop = Counter({start: n})
    tail = Counter()
    for t in range(generations):
        if mode == "shared":
            shifts = [(weather.choice((-1, 1)) if weather.random() < q else 0, 1)]
        else:
            shifts = [(-1, q/2), (0, 1-q), (1, q/2)]
        # Marginalize the shock on each reproductive opportunity before
        # sampling parents. Each component gets its realized resource yield.
        proposals = [(k, i, max(2, k+d), pop[k, i]*pr*offer(max(2, k+d)))
                     for k, i in sorted(pop) for d, pr in shifts if pr > 0]
        weights = list(accumulate(x[3] for x in proposals))
        if not weights[-1]:
            return None
        out = Counter()
        for _ in range(n):
            while True:
                k, i, active, _ = proposals[bisect(weights, rng.random()*weights[-1])]
                if intact(rng, active, i, False):
                    break
            if mode == "carried":
                k = active
            m = rng.randrange(100)
            if m == 0:
                k += 1
            elif m == 1:
                k = max(2, k-1)
            elif m == 2:
                i = min(10, i+1)
            elif m == 3:
                i = max(0, i-1)
            out[k, i] += 1
        pop = out
        if t >= generations-100:
            for (k, i), count in pop.items():
                tail[k] += count
    assert sum(tail.values()) == 100*n
    return max(sorted(tail), key=tail.get), tail[12]/(100*n), tail[13]/(100*n)


def main():
    for mode, q, warm in [('temporary', 1, False), ('temporary', 1, True),
                          ('temporary', 0, False), ('temporary', .5, False),
                          ('temporary', .75, False), ('shared', 1, False),
                          ('carried', 1, False)]:
        runs = [run(seed, q, mode, (13, 10) if warm else (4, 0)) for seed in range(16)]
        live = [r for r in runs if r is not None]
        print(mode, q, warm, len(live), sorted(Counter(r[0] for r in live).items()),
              median(r[1] for r in live), median(r[2] for r in live), flush=True)


def followup():
    for start, horizon in [((4, 10), 500), ((12, 10), 500), ((4, 0), 2000)]:
        runs = [run(seed, 1, 'temporary', start, horizon) for seed in range(16)]
        print(start, horizon, sorted(Counter(r[0] for r in runs).items()),
              median(r[1] for r in runs), flush=True)


if __name__ == "__main__":
    import sys
    if "--followup" in sys.argv:
        followup()
    else:
        main()
