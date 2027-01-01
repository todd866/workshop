"""Reproduce the exchange and enumerate multisets with rigorous kernel enclosures."""
from cmath import exp, pi
from itertools import combinations_with_replacement, product
from math import isqrt, sqrt, comb

S = 10**12
# (a + b sqrt(c)) / n^2 for successive odd separations up to the valley.
ROWS = {
    2: [(2, 0, 0)],
    3: [(4, 0, 0), (1, 0, 0)],
    4: [(4, 2, 2), (4, -2, 2)],
    5: [(6, 2, 5), (6, -2, 5), (1, 0, 0)],
    6: [(8, 4, 3), (2, 0, 0), (8, -4, 3)],
}


def bounds(n, d):
    if d == 0:
        return S, S
    if d % 2 == 0:
        return 0, 0
    a, b, c = ROWS[n][min(d, 2*n-d)//2]
    root = isqrt(c*S*S)
    low = a*S + min(b*root, b*(root+1))
    high = a*S + max(b*root, b*(root+1))
    return low//(n*n), -(-high//(n*n))


def exchange(n, row):
    # Independent numerical evaluation with two unequal unit-energy waveforms.
    f = [0.6j, 0.8]
    g = [-0.8, 0.6j]
    turns = [exp(1j*(0.174 + pi*d/n)) for d in range(2*n)]
    count = 0
    for i, j in product(range(2*n), repeat=2):
        u, v = turns[i], turns[j]
        loss = [0.0, 0.0]
        for x, y in zip(f, g):
            for side, (ref, rot, sign) in enumerate(((x, u, 1), (y, v, -1))):
                wave = [(sign*x*u**k + y*v**k)/sqrt(2) for k in range(n)]
                tap = sum(q*rot.conjugate()**k for k, q in enumerate(wave))/sqrt(n)
                loss[side] += abs((sqrt(2/n)*tap-ref)/sqrt(2))**2
        lo, hi = row[(i-j) % (2*n)]
        for val in loss:
            assert lo/S - 1e-13 <= 2*val <= hi/S + 1e-13
        count += 1
    return count


def enumerate_states(n, row):
    slots = range(2*n)
    perfect = []
    checked = 0
    min_gain = n*S
    for state in combinations_with_replacement(slots, n):
        checked += 1
        if all(row[(x-y) % (2*n)][1] == 0
               for k, x in enumerate(state) for y in state[:k]):
            perfect.append(state)
            continue
        best = 0
        for i, x in enumerate(state):
            rivals = state[:i] + state[i+1:]
            old = sum(row[(x-y) % (2*n)][0] for y in rivals)
            new = min(sum(row[(z-y) % (2*n)][1] for y in rivals) for z in slots)
            best = max(best, old-new)
        assert 2*n*n*best >= S, (state, best)
        min_gain = min(best, min_gain)
    assert checked == comb(3*n-1, n)
    assert perfect == [tuple(range(0, 2*n, 2)), tuple(range(1, 2*n, 2))]
    return checked, min_gain


if __name__ == "__main__":
    assert __debug__, "Run without -O"
    for size in ROWS:
        weights = [bounds(size, d) for d in range(2*size)]
        for gap, (l, h) in enumerate(weights):
            assert (l == h == 0 or l == h == S) if gap % 2 == 0 else 0 < l <= h < S
        pairs = exchange(size, weights)
        total, certificate = enumerate_states(size, weights)
        print(f"n={size} pair tests={pairs} multisets={total} perfect=2 "
              f"guaranteed gain >= {certificate}/{S} away from perfect")
