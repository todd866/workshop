"""Exact phase-grid counts plus independent numerical storage checks."""
from fractions import Fraction as F
from math import pi, cos, sin, acos
from itertools import product

C = F(2, 9)
# 24 initial phases, including both marginal phase offsets.
# Count the open and closed arcs separately.
for size in (12, 24, 48, 96):
    good = [k for k in range(size) if 6*min(k,size-k) <= size]
    assert len(good) == size//3+1
    assert sum(6*min(k,size-k) < size for k in good) == size//3-1
    assert sum(1 for k in good if 6*min(k,size-k) == size) == 2

# Continuous-phase mean growth boundary.
assert max(b for b in range(30) if F(b, 12) <= 1) == 12
assert F(1, 4) > C
assert pi/(54*0.25) > float(C)

def peak_debt(w, v):
    a = acos(1-2/(3*w))
    return (w*sin(a)-(w-2/3)*a)/(3*v)


def step_debt(w, v, phi, n):
    # Integrate each port exactly over each grid cell, lose overflow at C.
    # Uncapped debt relative to full, so the maximum is required capacity.
    debt = peak = 0.0
    dt = pi/(v*n)
    for i in range(2*n):
        flow = w*(dt+(sin(2*phi+2*v*(i+1)*dt)-sin(2*phi+2*v*i*dt))/(2*v))/3
        debt = max(0.0, debt+float(C)*dt-flow)
        peak = max(peak, debt)
    return peak


cases = 0
for v, w, phi in product((0.25, 0.75, 1, 1.5), (2/3, 0.7, 0.8, 8/9, 1),
                         (0, 0.34, pi/3, 2*pi/3)):
    assert abs(step_debt(w, v, phi, 2048)-peak_debt(w, v)) < 0.000004
    cases += 1

for i in range(4096):
    t = i*pi/4096
    p = [2*cos(t-j*pi/3)**2/3 for j in range(3)]
    assert abs(sum(p)-1) < 1e-12 and min(p) <= 1/6+1e-12
    assert abs(cos(t)**2+cos(t-pi/2)**2-1) < 1e-12

# A small open interval of high-gain signals survives below speed one.
assert peak_debt(0.9, 0.9) < float(C)
assert 1/(1+0.9**2/8) > 0.9
print(cases, "storage traces, 4096 orientations and four phase grids passed")
