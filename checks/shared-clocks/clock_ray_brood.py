"""Local outbreeding and sibling retention. Python 3.10+, standard library."""
from collections import defaultdict
from contextlib import redirect_stdout
from fractions import Fraction as F
from io import StringIO
from itertools import combinations, combinations_with_replacement
from math import isclose

with redirect_stdout(StringIO()):
    import clock_ray_toll as toll

kinds = "BHSR"
pairs = ["".join(t) for t in combinations_with_replacement(kinds, 2)]


def pair(a, b):
    return a+b if a+b in pairs else b+a


def kernel(fee, alpha):
    # Tag actual children by parent, even when both have the same strategy.
    # Each local pair has mass one. Record the unpaired traveller separately.
    rows = {}
    for ab in pairs:
        a, b = ab
        rates = [F(t in "SR", 2) for t in ab]
        outcomes = toll.local_law(toll.order(a, b, fee), rates)
        local, pool = defaultdict(F), defaultdict(F)
        for (left, right), mass in outcomes.items():
            kids = [0]*left + [1]*right
            assert 2 <= len(kids) <= 3
            if len(kids) == 2:
                local[ab[kids[0]] + ab[kids[1]]] += mass
                continue
            choices = list(combinations(range(3), 2))
            linked = [(i, j) for i, j in choices if kids[i] == kids[j]]
            for i, j in choices:
                p = (1-alpha)/3 + (alpha/len(linked) if (i, j) in linked else 0)
                local[ab[kids[i]]+ab[kids[j]]] += mass*p
                pool[ab[kids[3-i-j]]] += mass*p
        assert sum(local.values()) == 1 and 0 <= sum(pool.values()) <= 1
        for t in kinds:
            got = sum(z*key.count(t) for key, z in local.items()) + pool.get(t, 0)
            assert got == sum(z*(x*(a == t)+y*(b == t)) for (x, y), z in outcomes.items())
        rows[ab] = local, pool
    return rows


def step(state, rows):
    loc, pool = defaultdict(int), defaultdict(int)
    for t, x in state.items():
        local, travellers = rows[t]
        for u, p in local.items():
            loc[u] += x*p
        for u, p in travellers.items():
            pool[u] += x*p
    d = sum(pool.values())
    assert d > 0
    for a, u in pool.items():
        for b, v in pool.items():
            loc[pair(a, b)] += u*v/(2*d)
    return {t: mass/(1+d/2) for t, mass in loc.items()}


def reduced(i, m, k, w, loss):
    d = 1-loss*i
    z = (1-loss)*i + (w*(1-k)+(1-w)*k)*m
    t = 1+d/2
    return ((i+k*w*m+z*z/(2*d))/t,
            ((1-k)*m+z*(d-z)/d)/t)


def drift(k, i):
    return (8*k-(3-i)*(1-i))*(3-i)+4*i*k*k*(1-i)


def share(x, a):
    return sum(v*k.count(a) for k, v in x.items())/2


def grid():
    tests = 0
    for fee in (1, 9):
        for alpha in (F(0), F(1, 32), F(1, 16), F(1, 4), F(1)):
            k = (1+2*alpha)/3
            rows = kernel(fee, alpha)
            for a in "BS":
                w = F(2, 3) if a == "B" else F(5 if fee == 1 else 3, 6)
                loss = F(1, 3) if a == "B" else F(3, 32)
                for u in range(13):
                    for v in range(13-u):
                        i, m = F(u, 12), F(v, 12)
                        x = {a+a: i, pair(a, "H"): m, "HH": 1-i-m}
                        y = step(x, rows)
                        assert sum(y.values()) == 1 and min(y.values()) >= 0
                        assert reduced(i, m, k, w, loss) == (y[a+a], y[pair(a, "H")])
                        t = 1+(1-loss*i)/2
                        assert 2*t*(share(y, a)-share(x, a)) == (
                            (w-F(1, 2))*m-loss*i*(1-share(x, a)))
                        tests += 1
    print("Exact local/pooled transitions", tests)


def rare_blocks():
    # Each column of the first derivative at HH comes from one local pair
    # plus one H partner per rare migrant. Rare-rare migrant pairs are quadratic.
    for fee in (1, 9):
        for alpha in (F(0), F(1, 16), F(1)):
            k = (1+2*alpha)/3
            rows = kernel(fee, alpha)
            margins = []
            for a in "BSR":
                loss, t, b = {
                    "B": (F(1, 3), F(5, 3), F(2, 3)),
                    "S": (F(3, 32), F(11, 6) if fee == 1 else F(3, 2),
                          F(5, 6) if fee == 1 else F(1, 2)),
                    "R": (F(0), F(61, 48), F(5, 16)),
                }[a]
                cross = pair(a, "H")
                for key, col in [(a+a, (1, 1-loss)), (cross, (k*b, t-2*k*b))]:
                    loc, travellers = rows[key]
                    assert (loc.get(a+a, 0), loc.get(cross, 0)+travellers.get(a, 0)) == col
                margins.append(F(3, 4)-t/2+k*loss*b)
            for a, b in combinations("BSR", 2):
                loc, _ = rows[pair(a, b)]
                assert 0 <= loc.get(pair(a, b), 0) <= 1
            assert (min(margins) > 0) == (fee == 9 and alpha > F(1, 16))
            if fee == 1:
                assert margins[1] < 0
            if fee == 9 and alpha == F(1, 16):
                assert min(margins) == 0
    print("Rare blocks and boundary margins passed")


def equilibrium(alpha):
    k = (1+2*alpha)/3
    if k >= F(3, 8):
        return F(0), F(0)
    l, r = F(0), F(1)
    for _ in range(70):
        mid = (l+r)/2
        if drift(k, mid) < 0:
            l = mid
        else:
            r = mid
    assert drift(k, l) < 0 <= drift(k, r)
    return 2*l/(1+l), 2*r/(1+r)


def illustrate(fee, alpha, n=3000):
    exact = kernel(fee, alpha)
    rows = {t: tuple({a: float(p) for a, p in d.items()} for d in row)
            for t, row in exact.items()}
    state = {ab: (1 if ab[0] == ab[1] else 2)/16 for ab in pairs}
    for _ in range(n):
        state = step(state, rows)
        # Suppress roundoff in the unit-mass invariant.
        norm = sum(state.values())
        assert isclose(norm, 1, abs_tol=1e-12, rel_tol=0)
        state = {t: z/norm for t, z in state.items()}
    print("fee", fee, "bond", alpha, "generation", n,
          "B H S R", *(f"{share(state, t):.9g}" for t in kinds))


if __name__ == "__main__":
    grid()
    rare_blocks()
    for alpha in (F(0), F(1, 100), F(3, 100), F(6, 100), F(1, 16), F(1)):
        a, b = equilibrium(alpha)
        print("bond", alpha, "blind rival equilibrium", float(a), float(b))
        if alpha == 0:
            assert F(15182603, 10**8) < a <= b < F(15182604, 10**8)
    for price in (1, 9):
        for bond in (F(0), F(1, 16), F(1)):
            illustrate(price, bond)
