"""Python 3.10+. Exact finite assembly checks and a numerical two-site control."""
from fractions import Fraction as F
from itertools import permutations
from math import exp, pi, sqrt
from cmath import exp as wave

v = F(13, 10)
speeds = [v+F(7**i, 10000000) for i in range(6)]
assert sum((x-v)**2 for x in speeds) < F(1, 128)**2
edges = [(0, 1), (1, 2), (1, 3), (3, 4), (3, 5)]


def mean(group):
    return sum(speeds[i] for i in group)/len(group)


joins = set()
for order in permutations(edges):
    groups = [{i} for i in range(6)]
    for a, b in order:
        left = next(g for g in groups if a in g)
        right = next(g for g in groups if b in g)
        assert left != right and mean(left) != mean(right)
        joins.add((tuple(sorted(left)), tuple(sorted(right))))
        groups.remove(left)
        groups.remove(right)
        groups.append(left | right)
    assert len(groups) == 1
print("120 possible merge orders,", len(joins), "distinct component pairs")
# Equal means can block the final join even with distinct initial speeds.
assert F(1+4, 2) == F(2+3, 2)


def trace(coupled, dt):
    omega, gap, tau = 1.3, 0.01, sqrt(1/8)
    assert gap**2/2 < (1/128)**2
    decay = exp(-dt/tau)
    initial = [1/(1+1j*tau*(omega+d)) for d in (-gap/2, gap/2)]
    z = sum(initial)/2
    axes = [wave(-1j*k*pi/3) for k in range(3)]
    debt = [0.0]*3
    peak = 0.0
    for step in range(round(620/dt)):
        t = (step+0.5)*dt
        # Exact angular solutions. Midpoint input held through a filter step.
        half = gap/(2*sqrt(2))*wave(1j*sqrt(2)*t).imag if coupled else gap*t/2
        signal = wave(1j*omega*t)*wave(1j*half).real
        mid = sqrt(decay)*z+(1-sqrt(decay))*signal
        z = decay*z+(1-decay)*signal
        for k, axis in enumerate(axes):
            debt[k] = max(0.0, debt[k]+dt*(2/9-2/3*(mid*axis).real**2))
            peak = max(peak, debt[k])
        if peak > 2/9:
            return t, peak
    return None, peak


for dt in (0.02, 0.01, 0.005):
    free, _ = trace(False, dt)
    failure, peak = trace(True, dt)
    assert free is not None and free < 604
    assert failure is None and peak < 0.2
    print(dt, "free failure", free, "coupled max debt", peak)
