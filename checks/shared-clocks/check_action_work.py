"""Exact passive rearrangement checks for two-counter shells."""
from fractions import Fraction as F
from itertools import product
from math import ceil
from random import Random


def levels(q, e):
    rates, energies = [0], [0]
    for qi, ei in zip(q, e, strict=True):
        rates += [z + qi for z in rates]
        energies += [z + ei for z in energies]
    cap = ceil(sum(q))
    return [cap + 1 - ceil(z) for z in rates], energies


def work(weights, energies):
    before = sum(w * e for w, e in zip(weights, energies))
    after = sum(w * e for w, e in zip(sorted(weights, reverse=True), sorted(energies)))
    return F(before - after, sum(weights))


def paired(n):
    w, e = levels([1, 2]*n, [2, 1]*n)
    mask = sum(1 << (2*i) for i in range(n))
    def swap(i):
        return ((i & mask) << 1) | ((i >> 1) & mask)
    released = sum(p*(e[i]-e[swap(i)]) for i, p in enumerate(w))
    assert F(released, sum(w)) == work(w, e) == F(n, 2*(3*n+2))
    print(n, len(w), work(w, e), F(n, 10))


def check(q, e):
    w, levels_e = levels(q, e)
    value = work(w, levels_e)
    D = F(2*sum(w), len(w))
    for a in (F(1, 2), F(1), F(2)):
        error = sum((ei-a*qi)**2 for qi, ei in zip(q, e))
        ceiling = error if all(int(v)==v for v in q) else 2*error+8*a*a
        assert 0 <= value <= ceiling/(4*a*D)
    if q == e:
        assert value == 0


if __name__ == "__main__":
    print("pairs, strings, whole, independent")
    for n in range(1, 10):
        paired(n)
    for vals in product((1, 2, 3), repeat=6):
        check(vals[:3], vals[3:])
    r = Random(501)
    for _ in range(120):
        check([F(r.randrange(1, 18), 5) for _ in range(7)],
              [F(r.randrange(1, 20), 3) for _ in range(7)])
    print("729 integer and 120 rational cases passed")
