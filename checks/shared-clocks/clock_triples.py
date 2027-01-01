"""Exhaustive sibling tables and exact checks of the failure recursion."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import sqrt


def tabulate(period, width, shift):
    counts = Counter()
    # x,y are free, so checking inverses also certifies both other pair laws.
    half = (period+1)//2
    for x, y in product(range(period), repeat=2):
        z = (2*y-x+shift) % period
        assert (2*y-z+shift) % period == x
        assert ((z+x-shift)*half) % period == y
        assert (2*(y+1)-(x+1)+shift) % period == (z+1) % period
        counts[x < width, y < width, z < width] += 1
    p = F(width, period)
    for size in (1, 2):
        for indices in combinations(range(3), size):
            n = sum(c for bits, c in counts.items() if all(bits[i] for i in indices))
            assert F(n, period**2) == p**size
    return counts


def check(period, width, shift, s, wanted):
    p = F(width, period)
    assert p == s*s
    counts = tabulate(period, width, shift)
    t = F(counts[True, True, True], period**2)
    assert t == wanted
    r = (1-3*s)/(3*(1-s))
    c = (p**3-t)/(1-p)**3
    # Enumerate independent child-support failures below unseeded children.
    for j in range(17):
        y = F(j, 16)
        q = (1-p)*y
        actual = 0
        for bits, n in counts.items():
            for fails in product((False, True), repeat=3):
                weight = y**sum(fails)*(1-y)**(3-sum(fails))
                ok = sum(b or not f for b, f in zip(bits, fails))
                actual += n*weight*(r*(ok < 1)+(1-r)*(ok < 2))
        actual *= (1-p)/period**2
        u = (1+s)*q
        assert actual*(1+s) == 2*u*u-(1+c)*u**3
    # Rounded diagnostic only. The proof uses rational bounds.
    limit = 0. if c > 0 else 1/((1+float(s))*(1-sqrt(float(-c))))
    if shift:
        assert c > 0
    else:
        assert c < 0 and limit >= float(1/(1+s))
    return limit


def main():
    total = cases = 0
    print("period width  one-input fraction   failure limit d=0   shifted")
    for m in (1, 3, 5, 9, 19):
        period = 9*m
        aligned = check(period, m, 0, F(1, 3), F(m*m+1, 2*period**2))
        shifted = check(period, m, 3*m, F(1, 3), 0)
        print(f"{period:6d} {m:5d} {0:19d} {aligned:19.9f} {shifted:9.1f}")
        total += 2*period**2
        cases += 2
    for ell in (3, 5, 7, 11, 21, 31):
        period = ell**2
        s = F(1, ell)
        r = (1-3*s)/(3*(1-s))
        aligned = check(period, 1, 0, s, F(1, period**2))
        shifted = check(period, 1, 1, s, 0)
        print(f"{period:6d} {1:5d} {str(r):>19s} {aligned:19.9f} {shifted:9.1f}")
        total += 2*period**2
        cases += 2
    print(f"{total} offset pairs, {cases} ensembles, {17*cases} exact recursion checks.")


if __name__ == "__main__":
    main()
