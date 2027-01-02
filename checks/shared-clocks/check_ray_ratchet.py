"""Exact permutation checks and approximate energy-store traces, Python 3.10+."""
from itertools import permutations
from cmath import exp
from math import gcd, pi, sqrt

cases = 0
for m in range(1, 7):
    for step in permutations(range(m)):
        for free in range(1, 1 << m):
            viable = [i for i in range(m) if free >> i & 1]
            for n in range(1, m+1):
                viable = [step[i] for i in viable if not (free >> step[i] & 1)]
                assert (n+1)*len(viable) <= m
                cases += 1
    for width in range(1, m+1):
        # Exact circle rotation on a rational grid.
        assert next(k for k in range(1, m+1) if k*width % m == 0) == m//gcd(m, width)
    for n in range(m):
        # A cyclic shift with free states spaced n+1 apart attains floor(m/(n+1)).
        free = set(range(0, (m//(n+1))*(n+1), n+1))
        assert len(free) == m//(n+1)
        assert all((i+k) % m not in free for i in free for k in range(1, n+1))
    for i in range(m):
        assert (-(i+1)+1) % m == -i % m
print(cases, "permutation, free set and horizon cases")


def trace(m, dt):
    # m=None uses the integer register. Start immediately after meeting one.
    gap, v, tau, w = 0.01, 1.3, 1/sqrt(8), sqrt(2)
    axes = [exp(-1j*k*pi/3) for k in range(3)]
    release = (m-1)*pi/w if m else float("inf")
    z = sum(1/(1+1j*tau*(v+d)) for d in (-gap/2, gap/2))/2
    debt = [0.0]*3
    decay = exp(-dt/tau).real
    for step in range(round(500/dt)):
        t = (step+0.5)*dt
        if t < release:
            angle = gap/w*exp(1j*w*t).imag
        else:
            angle = (-1)**(m-1)*gap*(t-release)
            assert abs(angle) < 2*pi  # no second free crossing in this trace
        signal = exp(1j*v*t)*exp(1j*angle/2).real
        mid = sqrt(decay)*z+(1-sqrt(decay))*signal
        z = decay*z+(1-decay)*signal
        for j, axis in enumerate(axes):
            debt[j] = max(0.0, debt[j]+dt*(2/9-2/3*(mid*axis).real**2))
        if max(debt) > 2/9:
            assert release < t < release+pi/gap+3
            return t
    assert m is None
    return None


for m in (1, 2, 8, 64, None):
    coarse, fine = trace(m, 0.02), trace(m, 0.005)
    if m:
        assert abs(coarse-fine) < 0.05
    print(m, coarse, fine)
