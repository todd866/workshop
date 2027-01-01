"""Reproduce the local counts, threshold averages and finite-depth certificates."""
from fractions import Fraction as F
from itertools import product
from math import log, pi


def marginal_checks(P):
    w = 64*(P-1)**3
    # Six slots of two adjacent, disjoint triples. Trace out each possible slot.
    for i in range(6):
        for five in product(range(P), repeat=5):
            x = list(five)
            x.insert(i, 0)
            total = 0
            for j in range(P):
                x[i] = j
                a, b, c, d, e, f = x
                total += w if (a+b-c-d-e+f-1) % P == 0 else 1
            assert total == w+P-1
    print(f"{6*P**5:,} five-offset marginals checked at P={P}.")


def local_checks(L):
    P = L*L
    p, s = F(1, P), F(1, L)
    a = F(1, P-1)
    r = (1-3*s)/(3*(1-s))
    w = 64*(P-1)**3
    cases = 0
    for h in range(P):
        # Parent tests slot 1. Its three children test slot 0.
        match = h == 1
        same = F(w if match else 1, w+P-1)
        c = -a*a if match else a**3
        counts = [0]*4
        for x, y in product(range(P), repeat=2):
            z = (x+y+1-h) % P
            counts[sum(j == 0 for j in (x,y,z))] += 1
        for i, j in product(range(5), repeat=2):
            # Conditional failures below a nonseed, averaged over child marks.
            y = (same*i+(1-same)*j)/4
            fail = 0
            for seeds, n in enumerate(counts):
                for flags in product((0,1), repeat=3-seeds):
                    k = sum(flags)
                    weight = y**k*(1-y)**(len(flags)-k)
                    fail += n*weight*(r*(k==3)+(1-r)*(k>=2))
            u = (1+s)*(1-p)*y
            assert fail/P**2*(1+s)*(1-p) == u*u*(2-(1+c)*u)
            cases += 1
    return cases


def bounds(L):
    # Endpoints are multiples of 10^-32. On [0,5/4] each cubic is increasing.
    D = 10**32
    P = L*L
    b = P-1
    g = 64*b**3+b
    A = g*D
    mden = g*A*A*b*b
    xden = mden*b
    C, E = 2*A*b*b, 2*A*b**3
    def step(m, x, upper):
        y = (g-b)*m + b*x
        z = m + (g-1)*x
        nm = y*y*(C-(b*b-1)*y)
        nx = z*z*(E-(b**3+1)*z)
        if upper:
            return (nm+mden-1)//mden, (nx+xden-1)//xden
        return nm//mden, nx//xden
    ml = xl = (D*(L+1)*b)//L**3
    mh = xh = (D*(L+1)*b+L**3-1)//L**3
    n = 0
    while 8*xl > D:
        ml, xl = step(ml, xl, False)
        mh, xh = step(mh, xh, True)
        n += 1
        assert D <= ml <= mh <= 5*D//4 and 0 <= xl <= xh <= 5*D//4
        if n == P:
            # At least P-1 slots must succeed for a unique gap.
            one_period = (P-F(ml+b*xl,D)*L/(L+1))/b
        assert n < 5*L**3
    assert 8*xh <= D and n>P
    k = (P**6).bit_length()
    for _ in range(k):
        ml, xl = step(ml, xl, False)
        mh, xh = step(mh, xh, True)
        assert D <= ml <= mh <= 5*D//4 and 0 <= xl <= xh <= 5*D//4
    good = F(ml-b*xh,D)*L/(L+1)
    assert 0 < good <= 1 and 0 <= one_period < good
    # Round probability guarantees outwards. Ratios are descriptive only.
    print(f"{P:5d} {n:8d} {n/b**1.5:10.6f} {n+k:8d}  "
          f"{-(-one_period*10**6//1)/10**6:.6f}      "
          f"{(good*10**6//1)/10**6:.6f}     {log(64*b**3):8.3f}")


if __name__ == "__main__":
    marginal_checks(9)
    print(sum(local_checks(i) for i in (3, 5, 7)), "exact conditional recursions checked.")
    print("    P    depth  depth/b^1.5   final   early upper  final lower    betaJ")
    for ell in (3, 5, 9, 15, 21, 31, 51):
        bounds(ell)
    print(f"Limit of depth/b^1.5 is pi = {pi:.6f}, b = P-1.")
