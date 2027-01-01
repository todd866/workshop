"""Energy selection on a ring. Exact exhaustive checks, no Monte Carlo."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
from functools import lru_cache
from kit_mixer import tables

Q = F(1, 4)
PILOT = F(3, 16)
SWAP = F(1, 4)
RULES = tuple(product(range(2), repeat=4))
X = (1, 0, 0, 1)
REVERSE = (0, 1, 1, 0)
IDLE = (0, 0, 0, 0)


def scores(steps, rule):
    # steps counts d->x on a closed word. y=x XOR z. A shock and
    # a decision each swap the same two physical fuel addresses.
    total = 4 * sum(steps.values())
    wrong = acts = 0
    for (d, x), n in steps.items():
        for z, weight in ((0, 3), (1, 1)):
            action = rule[2*d + (x ^ z)]
            wrong += n * weight * (action ^ z)
            acts += n * weight * action
    return 1 - 2*F(wrong, total), F(acts, total), PILOT if rule[:2] != rule[2:] else 0


def law(a, k, rule):
    # k is the number of positive runs. Each off-diagonal pair occurs k times.
    return scores({(0, 0): a-k, (0, 1): k, (1, 0): k, (1, 1): a-k}, rule)


def paired(a, k, rule, b, l, other):
    # Direct physical check against the factorisation. Keep the final
    # orientation of the fuel pair rather than a score for agreement.
    def listings(width, runs, f):
        for d, x, z in product(range(2), repeat=3):
            n = runs if d != x else width-runs
            yield z, f[2*d+(x ^ z)], n*(1 if z else 3)
    hits = 0
    for (z, u, n), (w, v, m) in product(listings(a, k, rule), listings(b, l, other)):
        bank = (0, 1)
        for toggle in (z, w, u, v):
            if toggle:
                bank = bank[::-1]
        hits += n*m*bank[1]
    return F(hits, 64*a*b)


def check_words():
    count = 0
    for a in range(1, 8):
        seen = Counter()
        for word in tables(a):
            bits = tuple(int(x > 0) for x in word)
            steps = Counter(zip(bits, bits[1:]+bits[:1]))
            k = steps[0, 1]
            assert steps[1, 0] == k and 1 <= k <= a
            seen[k] += 1
            for rule in RULES:
                assert scores(steps, rule) == law(a, k, rule)
                count += 1
        assert set(seen) == set(range(1, a+1)) and seen[a] == 2
        assert sum(seen.values()) == comb(2*a, a)
    print("word/rule cases", count)


def check_pairs():
    options = [(a, k, f) for a in range(1, 4) for k in range(1, a+1) for f in RULES]
    for x, y in product(options, repeat=2):
        assert paired(*x, *y) == (1 + law(*x)[0]*law(*y)[0])/2
    print("direct two-patch trials", len(options)**2)


@lru_cache(maxsize=None)
def payoff(state, left, right, size=10, price=SWAP):
    r, action, fee = state
    own = (F(1)+r*r)/2
    sides = (F(1)+r*left)/2 + (F(1)+r*right)/2
    return (2*(size-1)*own + sides)/(2*size) - fee - price*action


PERFECT = law(1, 1, X)
MIRROR = law(1, 1, REVERSE)
PASSIVE = law(1, 1, IDLE)
assert PERFECT == (1, Q, PILOT) and MIRROR == (-1, 1-Q, PILOT)


def delta(state, t, u):
    r, action, fee = state
    value = payoff(PERFECT, t, r) - payoff(state, 1, u)
    assert value == F(9, 20)*(1-r*r) + (t-r*u)/40 + fee-PILOT + SWAP*(action-Q)
    return value


def check_edges():
    records = {}
    for a in range(1, 41):
        for k, rule in product(range(1, a+1), RULES):
            state = law(a, k, rule)
            r, act, fee = state
            assert (r == 1) == (rule == X and k == a)
            if rule in (X, REVERSE):
                assert act == F(1, 2)-r/4 and abs(r) == abs(1-F(2*k, a))
            elif fee:
                assert abs(r) <= F(3, 4) and act >= F(1, 8)
            else:
                assert abs(r) <= F(1, 2)
            if r == 1:
                continue
            if sum(rule) == 1:
                assert payoff(state, 1 if r > 0 else -1, 1 if r > 0 else -1) < payoff(PASSIVE, -1, -1)
            # t lies in [-1,1]. At a genuine singleton the other flank
            # u cannot be perfect. Its maximum is bounded by the width cap.
            records[state] = min(a, records.get(state, a))
    for cap in (15, 38, 39, 40):
        best_other = max(s[0] for s, a in records.items() if a <= cap)
        assert best_other == 1-F(2, cap)
        margins = []
        for state, a in records.items():
            if a > cap:
                continue
            r = state[0]
            worst = 1 if r >= 0 else -1
            margins.append((delta(state, -1, worst),
                            delta(state, -1, best_other if r >= 0 else -1),
                            delta(state, 1, worst)))
        exposed, single, backed = map(min, zip(*margins))
        assert (exposed > 0) == (cap <= 38)
        assert (single > 0) == (cap <= 39)
        assert backed > 0
        print("cap, exposed, singleton, backed", cap, exposed, single, backed)
    assert delta(law(39, 38, X), -1, 1) == -F(11, 20280)
    assert delta(law(39, 38, X), -1, F(37, 39)) == F(41, 60840)
    assert delta(law(40, 39, X), -1, F(19, 20)) == -F(9, 16000)
    print("distinct nonperfect types", len(records))


def contest(ring, i):
    """Compare adjacent colonies, using the two distinct outside flanks."""
    n = len(ring)
    j = (i+1) % n
    x, y = ring[i], ring[j]
    wx = payoff(x, ring[i-1][0], y[0])
    wy = payoff(y, x[0], ring[(j+1) % n][0])
    after = list(ring)
    if wx > wy:
        after[j] = x
    if wx < wy:
        after[i] = y
    return tuple(after)


def potential(ring):
    k = ring.count(PERFECT)
    p = sum(x == ring[i-1] == PERFECT for i, x in enumerate(ring))
    return k, p, (len(ring)-p)*(len(ring)+1)+k


def check_rings():
    count = 0
    weak, stronger = law(39, 38, X), law(40, 39, X)
    for near in (weak, stronger):
        for n in (4, 5, 6):
            for ring in product((PERFECT, MIRROR, PASSIVE, near), repeat=n):
                k, p, rank = potential(ring)
                if not 0 < k < n:
                    continue
                for i in range(n):
                    result = contest(ring, i)
                    k2, p2, rank2 = potential(result)
                    crosses = (ring[i] == PERFECT) != (ring[(i+1) % n] == PERFECT)
                    if not crosses:
                        assert (k, p) == (k2, p2)
                    elif near == weak or p:
                        assert k2 > 0 and rank2 < rank and p2 >= p
                    count += 1
    for near, other in ((weak, PERFECT), (stronger, stronger)):
        ring = (MIRROR, PERFECT, near, other)
        assert contest(ring, 1) == (MIRROR, near, near, other)
    # An isolated predictive patch displaces idle neighbours from size three.
    for n in range(1, 51):
        gap = payoff(PERFECT, Q*2, Q*2, n) - payoff(PASSIVE, 1, Q*2, n)
        assert gap == F(2*n-5, 16*n)
        assert (gap > 0) == (n >= 3)
    print("ring updates", count)


if __name__ == "__main__":
    check_words()
    check_pairs()
    check_edges()
    check_rings()
