"""Checks for CLOCK_ORIGIN.md. Python 3, standard library only."""
from fractions import Fraction as Q
from itertools import product
from math import exp, log1p, prod


def delays(n, dim):
    return [sum(min(i, n-i) for i in point)
            for point in product(range(n), repeat=dim)]


def all_from_one(dist, period):
    """Exact integral in unscaled delay units, expanded from the right end."""
    radius, n = max(dist), len(dist)
    if period <= radius:
        return Q(0)
    coeff = [1]
    for d in dist[1:]:
        assert d > 0
        coeff = [a*(radius-d) + b for a, b in zip(coeff+[0], [0]+coeff)]
    area = sum(Q(c * (period-radius)**(j+1), j+1) for j, c in enumerate(coeff))
    return area * n / period**n


def independent_check(dist, period):
    """Integrate via inclusion-exclusion over rivals for small examples."""
    radius, n = max(dist), len(dist)
    if period <= radius:
        return Q(0)
    area = Q(0)
    for selected in product([0, 1], repeat=n-1):
        degree = n-1-sum(selected)
        weight = prod(-d for d, bit in zip(dist[1:], selected) if bit)
        area += weight * Q(period**(degree+1)-radius**(degree+1), degree+1)
    return area * n / period**n


def verify():
    cases = alt = 0
    for dim in range(1, 4):
        for n in range(2, 65):
            if n**dim > 64:
                break
            d = delays(n, dim)
            radius, total = max(d), sum(d)
            assert len(d)*radius <= 2*total
            for p in sorted({1, radius, radius+1, 3*radius, total, 2*total, 10*total}):
                prob = all_from_one(d, p)
                cases += 1
                if len(d) <= 10:
                    assert prob == independent_check(d, p)
                    alt += 1
                if p <= radius:
                    assert prob == 0
                else:
                    upper = prod(Q(p-x, p) for x in d)
                    assert upper * Q(p-radius, p) <= prob <= upper
                    assert (1-radius/p)*exp(-total/(p-radius)) <= float(prob)+1e-14
                    assert float(prob) <= exp(-total/p)+1e-14
    # Independently assign every destination, checking the founder test and ties.
    tests = 0
    for n in range(2, 6):
        d = delays(n, 1)
        for t in product(range(5), repeat=n):
            winners = [i for i in range(n) if all(
                t[i]+d[(j-i) % n] < t[j] for j in range(n) if i != j)]
            owners = [i for i in range(n) if all(
                t[i]+d[(x-i) % n] < t[j]+d[(x-j) % n]
                for x in range(n) for j in range(n) if i != j)]
            assert winners == owners
            tests += 1
    print(f"{cases} exact integrals, {alt} second expansions, {tests} discrete ownership checks")
    print("ring N   P      D/P         lower          exact          upper")
    for n in (4, 8, 16, 32, 64, 1000):
        d = delays(n, 1)
        total = sum(d)
        for p in ([total] if n < 1000 else [10000, 250000, 1000000]):
            upper = exp(sum(log1p(-x/p) for x in d))
            exact = f"{float(all_from_one(d, p)):.8g}" if n <= 64 else "bounds only"
            print(f"{n:5} {p:8} {total/p:7.2f} {upper*(1-max(d)/p):14.8g} "
                  f"{exact:>14} {upper:14.8g}")


if __name__ == "__main__":
    verify()
