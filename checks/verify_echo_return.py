"""Enumerate phases and independent sensor errors with exact rational arithmetic."""
from fractions import Fraction as F
from itertools import product

signal = [2, 0, -1, 0, -1, 0]


def risk(weights, e):
    total = 0
    for t, signs in product(range(6), product((-1, 1), repeat=4)):
        error = signal[t] + sum(w*(signal[t-j]+e*s)
                                for j, (w, s) in enumerate(zip(weights, signs), 1))
        total += error**2
    return total/96


if __name__ == "__main__":
    for e in (F(0), F(1, 2), F(3, 4), F(1), F(2), F(3)):
        V = 1+e*e
        s = 1/(2*V)
        l = 1/(2*V-1)
        short = risk((0, s, 0, 0), e)
        long = risk((0, l, 0, l), e)
        literal = risk((0, 1, 0, 1), e)
        assert short == 1-1/(4*V) and long == 1-l and literal == 2*e*e
        gain = short-long
        assert gain == (2*V+1)/(4*V*(2*V-1))
        margin = gain-F(1, 10)
        first = 2//margin+1 if margin > 0 else None
        if first:
            assert (first-1)*margin <= 2 < first*margin
        print(e, short, literal, long, gain, first)


def outcomes(depth, k):
    # Integer counts for noise at -k, 0, k. All choices have variance one.
    weights = {-k: 1, 0: 2*k*k-2, k: 1}
    assert sum(x*x*w for x, w in weights.items()) == sum(weights.values())
    for t, offsets in product(range(6), product(weights, repeat=depth)):
        mass = 1
        for offset in offsets:
            mass *= weights[offset]
        if mass:
            key = tuple(signal[t-j]+z for j, z in enumerate(offsets, 1))
            yield key, signal[t], mass


def bayes(depth, k):
    cells = {}
    for key, y, mass in outcomes(depth, k):
        n, s, ss = cells.get(key, (0, 0, 0))
        cells[key] = (n+mass, s+mass*y, ss+mass*y*y)
    return sum(ss-F(s*s, n) for n, s, ss in cells.values())/(6*(2*k*k)**depth)


if __name__ == "__main__":
    for k in (1, 2, 3, 4):
        risks = [bayes(j, k) for j in (2, 3, 4)]
        assert F(7, 8) >= risks[0] >= risks[1] >= F(3, 4)
        assert risks[2] <= F(2, 3)
        if k == 4:
            assert risks == [F(3, 4), F(3, 4), 0]
        print('unit variance, amplitude', k, 'Bayes', *risks)
