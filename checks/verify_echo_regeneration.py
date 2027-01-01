"""Exact enumeration of noisy phase votes after partial replacement."""
from fractions import Fraction as Q
from itertools import product
from math import prod


def read(b, r, centre=0):
    mass = [(1+4*b)/5 if x == centre else (1-b)/5 for x in range(5)]
    dist = [(1-r)/5]*5
    for x, y, z in product(range(5), repeat=3):
        dist[y if y == z else x] += r*prod(mass[i] for i in (x, y, z))
    assert sum(dist) == 1
    assert len(set(dist[:centre]+dist[centre+1:])) == 1
    return (5*dist[centre]-1)/4


def check():
    cases = 0
    for i in range(15, 41):
        h = Q(i, 40)
        r = 5/(6+3*h-4*h*h)
        assert read(h, r) == h
        for j in range(1, 20):
            s = Q(j, 20)
            threshold = 20*(1+s)**2/(24*(1+s)**2+9*s)
            b = read(s*h, r)
            assert (b > s*h) == (r > threshold)
            assert (b == s*h) == (r == threshold)
            assert b <= h
            cases += 1
    print(cases, 'exact comparisons')
    for h in (Q(9, 20), Q(1, 2), Q(11, 20)):
        r = 5/(6+3*h-4*h*h)
        for centre in range(5):
            assert read(Q(0), r, centre) == 0
            b = h/2
            for depth in range(3):
                b = read(b, r, centre)
            assert (b > h/2) == (r > Q(10, 13))
            assert (b < h/2) == (r < Q(10, 13))
        print('survival', r, 'initial', float(h/2), 'after 27 leaves', float(b))


if __name__ == '__main__':
    check()
