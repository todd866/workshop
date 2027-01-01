"""RayHold. Exact first-return, signal and growth controls. Python 3.10+."""
from fractions import Fraction as Q
from itertools import permutations, product, combinations
from math import comb
from check_ray_detour import viable

S = Q(99, 100)
C = Q(19, 20)


def first(m, s):
    if m == 0:
        return Q(0)
    d = s
    for i in range(m-1, 0, -1):
        d = s*i/(m-s*(m-i)*d)
    return s*d


def resolvent(m, s):
    # Return probabilities of the unconstrained walk in the character basis.
    r = sum(comb(m, j)/(1-s*Q(m-2*j, m)) for j in range(m+1))/2**m
    return 1-1/r


def active(m, s, u, v):
    if u == 1:
        return Q(0)
    p = first(m, s*(1-u))/(1-u)
    return p*v/(1-(1-v)*p)


def independent(m, s, u, v):
    # Solve the live, uncommitted chain on every possible count of odd blocks.
    # Start at zero, demand a contact, then test the signal.
    n = m+1
    a = [[Q(i == j) for j in range(n+1)] for i in range(n)]
    for i in range(n):
        for j, weight in [(i-1, i), (i+1, m-i)]:
            if not weight:
                continue
            q = s*weight/m
            a[i][j] -= q*(1-(u if j else v))
            if j == 0:
                a[i][-1] += q*v
    for i in range(n):
        pivot = a[i][i]
        a[i] = [x/pivot for x in a[i]]
        for j in range(n):
            if i != j:
                z = a[j][i]
                a[j] = [x-z*y for x, y in zip(a[j], a[i])]
    return a[0][-1]


def pilot():
    triads = list(permutations((1, 2, 3)))
    for p in triads:
        for i, j in combinations(range(3), 2):
            q = list(p)
            q[i], q[j] = q[j], q[i]
            assert viable(q) != viable(p)
    count = 0
    for m in (1, 2, 3, 4):
        for rows in product(triads, repeat=m):
            p = tuple(x+3*i for i, row in enumerate(rows) for x in row)
            p += tuple(range(3*m+1, 33))
            assert viable(p) == all(viable(row) for row in rows)
            if viable(p):
                r = [4*31+i+j-2 for i, j in enumerate(p, 1)]
                assert Q(sum(x*x for x in r), 2*31**2) == (
                    Q(14560, 31)-64-Q(3, 31**2)*sum(row != (1, 2, 3) for row in rows))
            count += 1
    print("Physical channel schedules:", count)
    for row in triads:
        refresh = []
        for swaps in product(list(combinations(range(3), 2)), repeat=2):
            q = list(row)
            for i, j in swaps:
                q[i], q[j] = q[j], q[i]
            refresh.append(tuple(q))
        assert all(refresh.count(p) == (3 if viable(p) == viable(row) else 0)
                   for p in triads)
    spectra = set()
    records = set()
    for rows in product(((2, 3, 1), (3, 1, 2)), repeat=6):
        p = tuple(x+3*i for i, row in enumerate(rows) for x in row) + tuple(range(19, 33))
        assert viable(p)
        rates = tuple(4*31+i+j-2 for i, j in enumerate(p, 1))
        records.add(rates)
        spectra.add(tuple(sorted(rates)))
    assert len(records) == 64 and len(spectra) == 1
    print("Two-swap paths: 54. Labelled records: 64. Unlabelled spectra: 1.")


def bounds(m, u=Q(0), v=Q(1), c=C):
    a = [3*31+i for i in range(32)]
    b = [31+i for i in range(32)]
    energy = sum(x*x for x in a+b)
    assert Q(energy, 31**2) == Q(14560, 31)
    high = Q(sum((x+y)**2 for x, y in zip(a, b)), 2*energy)
    low = high - Q(3*m, energy)
    y = active(m, S, u, v)
    return 2*c*y*low, 2*c*y*high


def checks():
    grid = [Q(0), Q(1, 1000), Q(1, 500), Q(1, 2), Q(89, 100), Q(9, 10), Q(1)]
    count = 0
    for m in range(1, 11):
        for s in [Q(2, 3), S, Q(999, 1000)]:
            assert first(m, s) == resolvent(m, s)
            for u, v in product(grid, repeat=2):
                y = active(m, s, u, v)
                assert y == independent(m, s, u, v)
                assert y <= first(m, s)
                assert (y == first(m, s)) == (u == 0 and v == 1)
                count += 1
        print(m, "mean contacts", 2**m, "first", round(float(first(m, S)), 8),
              "offspring bounds", *(round(float(x), 8) for x in bounds(m)))
    assert bounds(6)[0] > 1 and 2*first(7, S) < 1
    assert bounds(6, c=Q(912, 1000))[0] > 1 and bounds(6, c=Q(911, 1000))[1] < 1
    assert bounds(6, u=Q(1, 1000))[0] > 1 and bounds(6, u=Q(1, 500))[1] < 1
    assert bounds(6, v=Q(9, 10))[0] > 1 and bounds(6, v=Q(89, 100))[1] < 1
    print(count, "policy/size/survival cases, independently solved")


if __name__ == "__main__":
    pilot()
    checks()
