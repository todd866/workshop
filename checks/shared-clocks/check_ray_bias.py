"""Finite cross-checks and seeded live runs for CLOCK_RAY_BIAS.md."""
from fractions import Fraction as F
from math import exp, expm1, factorial, prod, sqrt
from random import Random
from statistics import fmean, stdev


def margins():
    for n in range(4, 1001):
        m2, m4, m6 = (F(2, n)**i / (2*i+1) for i in (1, 2, 3))
        e, q = n*m2, n*m4
        ee = q+n*(n-1)*m2**2
        qe = n*m6+n*(n-1)*m4*m2
        low = (e-ee/4)/4 - n*(q/8+qe/32)
        assert low == F(1, 45)-F(13, 315*n) and low >= F(1, 84)
        assert ee <= F(8, 15)
        if not n%2:
            assert ((m2/2-(m4-m2*m2)/8)/2) == F(1, 6*n)-F(1, 45*n*n)
    print("exact moment comparisons", n-3)


def step(x, s, i):
    j = (i+1)%len(x)
    d = (x[i]-s[i]*x[j])/2
    x[i] -= d
    x[j] += s[i]*d
    return d*d


def tree(schedule):
    # Sum both actual probabilities and the majorant dropping no-flip factors.
    start = [F(-2, 3), F(1, 3), F(1, 6), F(-1, 2)]
    e = sum(a*a for a in start)
    weights = [F(0)]*(len(schedule)+1)
    probs = [F(0)]*len(weights)
    by_parity = [F(0), F(0)]
    for initial in (1, -1):
        def walk(x, s, index, k, w, probability):
            if index == len(schedule):
                weights[k] += w/2
                probs[k] += probability/2
                by_parity[(1+prod(s))//2] += probability/2
                return
            i = schedule[index]
            before = sum(a**4 for a in x)
            t = step(x, s, i)
            assert before-sum(a**4 for a in x) >= 2*t*t
            walk(x.copy(), s.copy(), index+1, k, w, probability*(1-t/2))
            s[i] *= -1
            walk(x, s, index+1, k+1, w*t/2, probability*t/2)
        walk(start.copy(), [initial, 1, 1, 1], 0, 0, F(1), F(1))
    assert sum(probs) == sum(by_parity) == 1
    for k, (p, w) in enumerate(zip(probs, weights)):
        assert p <= w <= (e/4)**k/factorial(k)
    return 2**(len(schedule)+1)


def exercise(n, mode, runs):
    rng = Random(7041+17*n+mode)
    order = list(range(n))
    if mode == 1:
        order = order[::2]+order[1::2]
    estimator, raw, locked = [], [], []
    for _ in range(runs):
        parity = rng.choice([-1, 1])
        # The choice of seam is immaterial by sign symmetry.
        s = [1]*(n-1)+[parity]
        x = [sqrt(2/n)*rng.uniform(-1, 1) for _ in range(n)]
        energy = sum(v*v for v in x)
        correction = 0.
        for sweep in range(4*n*n):
            if mode == 2:
                rng.shuffle(order)
            for i in order:
                t = step(x, s, i)
                energy -= 2*t
                correction -= parity*exp(-energy/2)*(expm1(-t)+t)
                if rng.random() < t/2:
                    parity *= -1
                    s[i] *= -1
            if sweep%4 != 3:
                continue
            assert abs(energy-sum(a*a for a in x)) < 1e-11
            residual = energy
            if parity == 1:
                g, total = 1, 0.
                for a, edge in zip(x, s):
                    total += g*a
                    g *= edge
                residual -= total*total/n
            if residual/4 < 1e-8:
                break
        else:
            raise ArithmeticError("unresolved tail")
        final = energy-residual
        locked.append(n*final)
        raw.append(parity)
        estimator.append(n*(correction-expm1(-final/2)))
    mean = fmean(estimator)
    se = stdev(estimator)/sqrt(runs)
    paired = [n*r-v for r, v in zip(raw, estimator)]
    assert abs(fmean(paired)) < 6*stdev(paired)/sqrt(runs)
    assert 1/84-6*se <= mean <= 44/45+6*se
    print(n, mode, runs, *(round(x, 6) for x in (mean, se, fmean(locked), fmean(raw))))


if __name__ == "__main__":
    margins()
    print("exact histories", tree([0, 2, 1, 3]*2)+tree([0, 1, 2, 3]*2))
    print("n order draws n*bias s.e. n*locked rawParity")
    for n in [4, 8, 16, 32]:
        for mode in range(3):
            exercise(n, mode, 2400 if n <= 8 else 1200 if n == 16 else 500)
