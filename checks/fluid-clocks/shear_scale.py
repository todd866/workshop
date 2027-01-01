"""Finite controls for ShearScale. Run with python3 -B shear_scale.py."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import sin, pi
from random import Random


def score_bounds(side, R, gain):
    # Rational enclosure of the load factor by consecutive Taylor sums.
    x = Q(-4*side, R)
    assert -4 <= x < 0
    t = s = Q(1)
    for j in range(1, 41):
        t *= x/j
        s += t
    return side*gain*(s+t*x/41), side*gain*s


def menu():
    # Rates 0..4, k=4, readings j/H, time window [0,1]. For fixed H and
    # digit width d, retain the best rank-normalised signal by direct hashing.
    R = 16
    opts = list(product(range(5), repeat=3))
    for h in (4, 8, 16, 32):
        lower, upper, best, tried = Q(0), Q(0), None, 0
        for d in range(1, R+1):
            D = d**3
            # Skip only when the universal rank bound excludes every side.
            top = Q(min(D, h)**2, D)
            if max(score_bounds(n, R, top)[1] for n in range(d, R+1, d)) < lower:
                continue
            rows, counts = {}, {}
            for y in opts:
                rows[y] = [sum(a*b for a,b in zip(y,r)) % h
                           for r in product(range(d), repeat=3)]
                counts[y] = Counter(rows[y])
            record, ties = Q(-1), []
            for y,z in product(opts, repeat=2):
                tried += 1
                trace = sum(i == j for i,j in zip(rows[y], rows[z]))
                power = sum(n*counts[z][i] for i,n in counts[y].items())
                work = Q(trace**2, power)
                assert work <= min(D,h)
                if work > record:
                    record, ties = work, []
                if work == record:
                    ties.append((y,z))
            for n in range(d, R+1, d):
                lo, hi = score_bounds(n, R, record**2/D)
                if hi < lower:
                    continue
                assert lo > upper
                lower, upper, best = lo, hi, (n, d, record/D, len(ties))
        print(f"H={h:2}, tested {tried} bank pairs, N,d,q,ties={best}")
        if h == 8:
            assert best == (4, 2, Q(1), 12)


def common():
    # Direct summation for four channels on roots 1,i,-1,-i. Choose a single
    # shared random time or two independent times, twice with replacement.
    def sample(t, s):
        return tuple((1j)**((s*j-t*i) % 4) for i,j in product(range(4),repeat=2))
    for shared in (False, True):
        choices = [sample(t,s) for t,s in product(range(4),repeat=2)
                   if not shared or t == s]
        trace, power = 0, 0
        for a,b in product(choices,repeat=2):
            v = [x+y for x,y in zip(a,b)]
            trace += int(sum(v[::5]).real)
            power += int(sum(x.real*x.real+x.imag*x.imag for x in v))
        assert Q(trace, 2*len(choices)**2) == (4 if shared else 1)
        assert Q(power, 4*len(choices)**2) == (10 if shared else Q(17,2))
    # Full Fourier ladder with common or independent draws. H=D.
    for d in range(2, 9):
        D = d**3
        linked = Q(D, 2*D-1)
        separate = Q(1, D**2+D-1)
        assert linked > Q(1, 2) and separate < Q(1,D)
    print("Shared and independent random-time second moments pass")


def irregular():
    # Numerical cross-check only. Integrate over the time difference
    # analytically and sample the probe positions. No tuned frequencies.
    rng = Random(815)
    for d in (2, 3, 4, 6):
        k, D = d*d, d**3
        shifts = [(a,b,c,(d-abs(a))*(d-abs(b))*(d-abs(c)))
                  for a,b,c in product(range(1-d,d),repeat=3) if (a,b,c)!=(0,0,0)]
        assert sum(w for _,_,_,w in shifts) == D*(D-1)
        total = 0.
        for _ in range(512):
            x,y,z = [k*pi*rng.random() for _ in range(3)]
            cross = 0.
            for a,b,c,w in shifts:
                t = a*x + b*y + c*z
                cross += w*((sin(t)/t)**2 if t else 1.)
            total += 1 + (1-1/D)*(1+cross/D)
        p = total/512
        assert 1 <= p <= 54
        print(f"d={d}, mean power/D {p:.5f}, estimated optimised q {1/p:.5f}")


def reference():
    # Compare exact integers in the linear-size witness and in its
    # N proportional to sqrt(R) counterfactual.
    for m in (2, 4, 8, 16, 32):
        R = m**4
        n = R//4
        assert (n//m)**3 * 64 == m**9
        assert (m**2//m)**3 == m**3
        assert 4*n == R
        for delta in (-m, m):
            if n+delta > 0:
                assert score_bounds(n, R, 1)[0] > score_bounds(n+delta, R, 1)[1]
    print("Witness and exponent controls pass")


if __name__ == "__main__":
    common()
    menu()
    irregular()
    reference()
