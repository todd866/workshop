"""Fourier coefficients of the exact conditional density matrices. No packages."""
from collections import Counter
from itertools import combinations, product
from fractions import Fraction as F


def check(q, R, twisted):
    states = list(product((0, 1), repeat=len(q)))
    amplitudes = {}
    z = 0
    for s in states:
        used = sum(a*b for a,b in zip(s,q))
        for j in range(R-used+1):
            m = R-used-j
            amplitudes[s,j] = (m, (-1)**(twisted*j*sum(s)))
            z += 1
    D = 2*R+2-sum(q)
    assert z == D*2**(len(q)-1)
    modes = {}
    for size in (1,2):
        for sites in combinations(range(len(q)),size):
            coeff = Counter()
            population = 0
            for (s,j),(m,a) in amplitudes.items():
                if not all(s[i] for i in sites):
                    continue
                population += 1
                t = tuple(0 if i in sites else b for i,b in enumerate(s))
                r,b = amplitudes[t,j]
                coeff[m-r] += a*b
            gap = sum(q[i] for i in sites)
            assert set(coeff) == {-gap}
            assert F(population,z) == F(D-gap,2**size*D)
            if twisted and size == 1:
                assert coeff[-gap] == 0
            else:
                assert coeff[-gap] == population
            modes[sites] = (-gap, F(coeff[-gap],z))
    return modes


if __name__ == "__main__":
    for twist in (False,True):
        print("twist",twist,check((2,4,8),15,twist))
    n = 0
    for count in range(2,6):
        for q in product((2,4,6),repeat=count):
            for spare in (1,3):
                for twist in (False,True):
                    check(q,sum(q)+spare,twist)
                    n += 1
    print(n,"state preparations checked")
