"""Exact contact blocks. Reuse EchoRenew's withdrawal calculation."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from verify_echo_renew import hold, release

START = (0, 3, 3, 3, 3)
DEN = 12*25*100**3


def hits(s, k):
    x = [5*n+8-k for n in s]
    x[0] += 5*k
    ss = sum(n*n for n in x)
    return [n*(10000+100*n-ss) for n in x]


@lru_cache(None)
def row(s, k):
    h = hits(s, k)
    delta = k*hits(s, 8)[0]+(8-k)*hits(s, 0)[0]-8*h[0]
    assert delta == 8*k*(8-k)*(2400-60*(5*s[0]+8+4*k)-80*(8-2*k))
    out = Counter()
    for i, count in enumerate(s):
        if count:
            for j, n in enumerate(h):
                t = list(s)
                t[i] -= 1
                t[j] += 1
                out[t[0], *sorted(t[1:], reverse=True)] += count*(100**3+20*n)
    assert sum(out.values()) == DEN
    return out


def run(mass, k, ticks):
    for _ in range(ticks):
        after = Counter()
        for s, w in mass.items():
            for t, n in row(s, k).items():
                after[t] += w*n
        mass = after
    return mass


def experiment(k, length, ticks=48):
    mass = {START: 1}
    if length == 0:  # independent exterior choice per read
        mass = run(mass, k, ticks)
        total = DEN**ticks
    else:
        assert ticks % length == 0
        for _ in range(ticks//length):
            fixed, flexible = (run(mass, j, length) for j in (8, 0))
            mass = {s: k*w+(8-k)*flexible[s] for s, w in fixed.items()}
        total = DEN**ticks * 8**(ticks//length)
    assert sum(mass.values()) == total
    return sum(F(w, total)*hold(s, 36, True) for s, w in mass.items() if s[0] > s[1])


if __name__ == '__main__':
    low, high = (release(k, 48)[1] for k in (0, 8))
    for k in (1, 2, 3, 4, 5, 6, 7):
        scores = [experiment(k, n) for n in (0, 1, 4, 12, 48)]
        assert scores[0] == release(k, 48)[1]
        assert scores[-1] == (k*high+(8-k)*low)/8
        print(k, *(round(float(s), 7) for s in scores), flush=True)



def balanced(k, block):
    """Rotate the onset uniformly. Every history has exactly 6k fixed ticks."""
    period = 8*block
    assert 48 % period == 0
    pooled = Counter()
    for offset in range(period):
        mass = {START: 1}
        fixed_ticks = 0
        for tick in range(48):
            fixed = (tick+offset) % period < k*block
            fixed_ticks += fixed
            mass = run(mass, 8 if fixed else 0, 1)
        assert fixed_ticks == 6*k
        pooled.update(mass)
    total = period*DEN**48
    assert sum(pooled.values()) == total
    return sum(F(w, total)*hold(s, 36, True) for s, w in pooled.items() if s[0] > s[1])


if __name__ == '__main__':
    for k in (1, 4, 7):
        print('balanced', k, *(round(float(balanced(k, b)), 7) for b in (1, 2, 3, 6)))
