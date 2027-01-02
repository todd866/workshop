"""Counter cycles, storage recovery and coverage. Python 3.10+, assertions on."""
from cmath import exp
from math import ceil, pi, sqrt

d = 0.01
h = pi/sqrt(2)
f = 2*pi/d
m = 1024
b = (m-1)*h
period = b+f
risk = f+32
assert b > 3*f+4
k = ceil(risk/h)
assert k == 298
good = [i for i in range(m) if risk <= i*h <= period-risk]
assert good == list(range(298, 1009))
assert sum(2*(m-i) for i in good) == 527562
assert sum(risk <= abs(i-j)*h <= period-risk for i in range(m) for j in range(m)) == 527562
assert 0.5447 < 1-2*risk/period < 0.5448
print("random time coverage bound", 1-2*risk/period)

# Every possible initial register visits exactly one free state per cycle.
for length in (2, 8, 64, 1024):
    for start in range(length):
        visits = [(start+i) % length for i in range(length)]
        assert visits.count(0) == 1 and len(set(visits)) == length


def simulate(dt):
    # From the start of a free flight. Finite transients are allowed.
    lag = 1/sqrt(8)
    decay = exp(-dt/lag).real
    z = 0j
    axes = [exp(-1j*i*pi/3) for i in range(3)]
    stores = [0.0]*3
    failed = []
    energy = 0.0
    for step in range(int(3*period/dt)):
        t = (step+0.5)*dt
        cycle, x = divmod(t, period)
        # Each free passage changes winding parity. The spring completes
        # m-1 half periods. Relative direction has no effect on the cosine.
        delta = d*x if x < f else 2*pi+d/sqrt(2)*exp(1j*sqrt(2)*(x-f)).imag
        signal = (-1)**int(cycle)*exp(1j*1.3*t)*exp(0.5j*delta).real
        mid = sqrt(decay)*z+(1-sqrt(decay))*signal
        z = decay*z+(1-decay)*signal
        missed = False
        for j, axis in enumerate(axes):
            supply = 2/3*(mid*axis).real**2*dt
            served = min(stores[j]+supply, 2/9*dt)
            if served < 2/9*dt:
                missed = True
            if cycle >= 1:
                energy += served
            stores[j] = min(2/9, stores[j]+supply-served)
        if missed:
            assert x < risk
        failed.append(missed)
    steps = round(period/(2*dt))
    assert any(failed[2*steps:4*steps])
    assert not any(a and c for a, c in zip(failed, failed[steps:]))
    rate = energy/(2*period)
    assert rate > 2/3*(b-1)/period
    print(dt, "single delivered rate", rate, "half-period joint misses", 0)


for step_size in (0.04, 0.02):
    simulate(step_size)
