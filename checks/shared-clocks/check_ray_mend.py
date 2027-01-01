"""RayMend. Exact four-site expectations, finite cases and a live process."""
from fractions import Fraction as Q
from itertools import product
from math import prod, sqrt
from random import Random


def contact(x, y, s, r=0):
    a, d = (x+s*y)/2, (x-s*y)/2
    return a+r, s*(a-r), d


def mechanics():
    grid = [Q(i, 4) for i in range(-4, 5)]
    for x, y, r, s in product(grid, grid, grid, [-1, 1]):
        u, v, w = contact(x, y, s, r)
        assert contact(u, v, s, w) == (x, y, r)
        assert x*x+y*y+2*r*r == u*u+v*v+2*w*w
    print("exact scattering cases", 2*len(grid)**3)


def quadrature():
    # Closed seven-point Newton-Cotes. Each variable has degree <= 6
    # since it reaches one of the first contacts and both later ones.
    weights = (41, 216, 27, 272, 27, 216, 41)
    for k in range(8):
        assert sum(w*Q(i-3, 3)**k for i, w in enumerate(weights))/840 == (
            Q(1, k+1) if k%2 == 0 else 0)
    means = {}
    for sign in [-1, 1]:
        sums = [0]*16
        for indices in product(range(7), repeat=4):
            # Inputs in thirds. Store squared waves in units of 1/144.
            x, y, z, w = [i-3 for i in indices]
            loss = (4*(x-y)**2, 4*(z-w)**2,
                    (x+y-z-w)**2, (z+w-sign*(x+y))**2)
            terms = [prod(weights[i] for i in indices)]
            for loss_j in loss:
                terms += [t*(144-loss_j) for t in terms]
            sums = [a+b for a, b in zip(sums, terms)]
        means[sign] = [Q(x, 840**4 * 144**mask.bit_count())
                       for mask, x in enumerate(sums)]
    changed = [j for j in range(16) if means[1][j] != means[-1][j]]
    assert changed == [12, 13, 14, 15], changed
    assert means[1][12]-means[-1][12] == Q(1, 72)
    print("bridge-only product difference", means[1][12]-means[-1][12])
    pos, neg = means[1][-1], means[-1][-1]
    A, D = (pos+neg)/2, (pos-neg)/2
    assert D == Q(49, 8100)
    # Each contact preserves the old sign in expectation by 1-loss.
    print("four-site mixed moments differing by parity, A, D", changed, A, D)
    print("compatible fractions one sweep and stationary",
          float((1+D)/2), float((1+D/(1-A))/2))
    # Mix over uniform initial wiring and integrate the actual transition law.
    laws = {z: Q(0) for z in product([-1, 1], repeat=4)}
    for old in laws:
        moments = means[prod(old)]
        for new in laws:
            # P(new_i | old_i, loss_i) = (1 + old_i new_i (1-loss_i))/2.
            coeff = [1]
            for x, y in zip(old, new):
                coeff += [c*x*y for c in coeff]
            laws[new] += sum(c*p for c, p in zip(coeff, moments))/256
    assert all(prob == (1+prod(z)*D)/16 for z, prob in laws.items())
    assert A == Q(521219, 907200)


def live(n, order, trials, seed):
    # Incompatible initial wiring. Stop each path at finite residual energy.
    rng = Random(seed)
    success = single = flips = 0
    shuffled = order is None
    if shuffled:
        order = list(range(n))
    worst = 0.
    for _ in range(trials):
        x = [rng.uniform(-1, 1)*sqrt(2/n) for _ in range(n)]
        wiring = [1]*(n-1)+[-1]
        count = 0
        initial = sum(t*t for t in x)
        loss = 0.
        for sweep in range(2000):
            if shuffled:
                rng.shuffle(order)
            for i in order:
                j = (i+1)%n
                x[i], x[j], d = contact(x[i], x[j], wiring[i])
                loss += 2*d*d
                if rng.random() < d*d/2:
                    wiring[i] *= -1
                    count += 1
            energy = sum(t*t for t in x)
            assert abs(initial-loss-energy) < 1e-11
            sign = prod(wiring)
            signed = [x[0]]
            g = 1
            for i in range(1, n):
                g *= wiring[i-1]
                signed.append(g*x[i])
            mean = sum(signed)/n
            residual = sum((a-mean)**2 for a in signed) if sign == 1 else energy
            if residual/4 < 1e-10:
                worst = max(worst, residual/4)
                break
        else:
            raise ArithmeticError("unresolved trajectory")
        # Count compatible wiring and nonzero rate separately if needed.
        if sign == 1 and abs(mean) > 1e-10:
            success += 1
            single += count == 1
        flips += count
    print(n, 'random' if shuffled else order[:4], trials, success, single, flips, worst)


if __name__ == "__main__":
    mechanics()
    quadrature()
    for n in [4, 8, 12]:
        live(n, None, 2000, 500+n)
        live(n, list(range(n)), 2000, 300+n)
        live(n, list(range(0, n, 2))+list(range(1, n, 2)), 2000, 400+n)
