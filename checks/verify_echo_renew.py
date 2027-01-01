"""Exact finite population after withdrawal. Label zero marks the old cue."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product


@lru_cache(None)
def kernel(state, voting):
    n = sum(state)
    # Retain with probability 4/5, otherwise redraw uniformly.
    draws = n**3 if voting else n
    hits = list(state)
    if voting:
        hits = [0]*5
        for i, j, k in product(range(5), repeat=3):
            hits[j if j == k else i] += state[i]*state[j]*state[k]
        assert hits == [x*(n*n+n*x-sum(z*z for z in state)) for x in state]
    out = Counter()
    for i, count in enumerate(state):
        if not count:
            continue
        for j, hit in enumerate(hits):
            nxt = list(state)
            nxt[i] -= 1
            nxt[j] += 1
            key = (nxt[0], *sorted(nxt[1:], reverse=True))
            out[key] += count*(draws+20*hit)
    assert sum(out.values()) == 25*n*draws
    return out


def survival(start, voting, steps):
    n = sum(start)
    denom = 25*n**(4 if voting else 2)
    live = {start: 1}
    for _ in range(steps):
        updated = Counter()
        for s, mass in live.items():
            for nxt, weight in kernel(s, voting).items():
                if nxt[0] > nxt[1]:
                    updated[nxt] += mass*weight
        live = updated
    return Fraction(sum(live.values()), denom**steps)


if __name__ == '__main__':
    for start in [(8, 5, 3, 2, 2), (8, 5, 5, 2, 0), (8, 3, 3, 3, 3), (8, 7, 3, 1, 1), (12, 2, 2, 2, 2)]:
        row = kernel(start, True)
        drift = Fraction(sum((s[0]-start[0])*w for s, w in row.items()), sum(row.values()))
        assert drift == {(8, 5, 3, 2, 2): Fraction(2, 625),
                         (8, 5, 5, 2, 0): -Fraction(4, 625),
                         (8, 3, 3, 3, 3): Fraction(1, 125),
                         (8, 7, 3, 1, 1): -Fraction(7, 625),
                         (12, 2, 2, 2, 2): Fraction(2, 125)}[start]
        scores = [survival(start, v, steps) for v, steps in
                  [(False, 60), (True, 60), (False, 180)]]
        print(start, drift, *(round(float(x), 7) for x in scores))


def release(k, ticks):
    """k of eight exterior slots hold the old cue. Others redraw per read."""
    mass = {(0, 3, 3, 3, 3): 1}
    for _ in range(ticks):
        updated = Counter()
        for s, w in mass.items():
            weights = [5*x+8-k for x in s]
            weights[0] += 5*k
            assert sum(weights) == 100
            ss = sum(x*x for x in weights)
            for i, count in enumerate(s):
                if count == 0:
                    continue
                for j, x in enumerate(weights):
                    hits = x*(10000+100*x-ss)
                    nxt = list(s)
                    nxt[i] -= 1
                    nxt[j] += 1
                    updated[(nxt[0], *sorted(nxt[1:], reverse=True))] += (
                        w*count*(1000000+20*hits))
        mass = updated
    total = (12*25*1000000)**ticks
    assert sum(mass.values()) == total
    leading = {s: w for s, w in mass.items() if s[0] > s[1]}
    return (Fraction(sum(leading.values()), total),
            sum(Fraction(w, total)*hold(s, 36, True) for s, w in leading.items()),
            sum(Fraction(w, total)*hold(s, 36, False) for s, w in leading.items()))


@lru_cache(None)
def hold(s, ticks, voting):
    if ticks == 0:
        return Fraction(1)
    return sum(w*hold(t, ticks-1, voting) for t, w in kernel(s, voting).items()
               if t[0] > t[1]) / (25*12**(4 if voting else 2))


if __name__ == '__main__':
    for k in (0, 4, 8):
        for ticks in (12, 48):
            a, b, c = release(k, ticks)
            assert 0 < c < b < a < 1
            print('removed', k, ticks, float(a), float(b), float(c))
