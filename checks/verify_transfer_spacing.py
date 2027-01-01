"""Exact schedule comparisons. No biological data or fitted parameters."""
from fractions import Fraction as F
from itertools import combinations, product


def gaps(t, n):
    for cuts in combinations(range(1, t), n-1):
        yield tuple(b-a for a, b in zip((0,)+cuts, cuts+(t,)))


def accuracy(gs, p):
    return (1 + sum(p**a for g in gs for a in range(g))/sum(gs))/2


def direct(read, retention):
    # Enumerate sign changes independently at each transition.
    score = 0
    for changes in product((-1, 1), repeat=3):
        weight = sign = 1
        hits = 1
        for tick, (change, p) in enumerate(zip(changes, retention), 1):
            weight *= (1 + change*p)/2
            sign *= change
            if tick == read:
                sign = 1
            hits += sign == 1
        score += weight * hits / 4
    return score


if __name__ == "__main__":
    checks = 0
    for t in range(1, 15):
        for p in (F(0), F(1, 4), F(1, 2), F(9, 10), F(1)):
            # Integer scores with a common denominator for each horizon.
            values = [sum(p.numerator**a * p.denominator**(t-a) for a in range(g))
                      for g in range(t+1)]
            for n in range(1, t+1):
                q, r = divmod(t, n)
                best = (n-r)*values[q] + (r*values[q+1] if r else 0)
                for gs in gaps(t, n):
                    score = sum(values[g] for g in gs)
                    assert score <= best
                    if 0 < p < 1:
                        assert (score == best) == (max(gs)-min(gs) <= 1)
                    checks += 1
    print(checks, "gap comparisons")
    gains = []
    for m in range(1, 65):
        p = F(9, 10)**m
        early, even = accuracy((1, 3), p), accuracy((2, 2), p)
        assert early == direct(1, [p]*3) and even == direct(2, [p]*3)
        assert even - early == p*(1-p)/8
        gains.append(even-early)
        if m in (1, 6, 7, 8, 16, 64):
            print(m, *(round(float(v)*100, 5) for v in (early, even, even-early)))
    assert gains.index(max(gains)) == 6
    # A fresh independent draw after the first tick, then persistence.
    assert direct(1, [F(0), F(1), F(1)]) == 1
    assert direct(2, [F(0), F(1), F(1)]) == F(7, 8)
