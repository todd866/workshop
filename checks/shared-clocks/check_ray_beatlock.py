"""RayBeatlock reduced Hamiltonian and free-flight control. Python 3.10+."""
from math import pi, sqrt, cos, sin

a = 512*sqrt(2)
k = 1e-8
lo, hi = 0.0099, 0.0101


def action(d):
    return pi*(a*d*d/4+d)


def gap(j):
    return 2*j/pi/(1+sqrt(1+a*j/pi))


def period(d):
    return pi*(a+2/d)


j0 = action(lo)
total = j0+action(hi)
r = gap(total/2)


def excess(j, z):
    x, y = gap(j), gap(total-j)
    return ((x-r)**2+(y-r)**2)/(2*(a*r+2))+k*(1+cos(2*pi*z))


assert 0 < excess(j0, 0.5) < k/2
assert 724 < a < 725 and 9 < a*r+2 < 10
for i in range(201):
    x = (900+i)*1e-5
    assert abs(gap(action(x))-x) < 1e-14
    assert 1/(a*x+2) < 1/8 and period(x) > 2700

# s1 starts half a turn ahead of s2. Locate two nearly simultaneous free centres.
for n in range(1, 113):
    t = (n-0.5)*period(lo)
    miss = abs(t-round(t/period(hi))*period(hi))
    if miss < 50:
        assert n == 112 and round(t/period(hi)) == 112
        print("uncoupled centre time and mismatch", t, miss)
        break
else:
    raise AssertionError("control failed")


def step(j, z, h):
    j += pi*h*k*sin(2*pi*z)
    z += h*(1/period(gap(j))-1/period(gap(total-j)))
    j += pi*h*k*sin(2*pi*z)
    return j, z


for dt in (40, 20):
    j, z = j0, 0.5
    drift, closest = 0.0, 0.5
    start = excess(j, z)
    steps = 4000000//dt
    for _ in range(steps):
        j, z = step(j, z, dt)
        drift = max(drift, abs(excess(j, z)-start)/start)
        closest = min(closest, z, 1-z)
    assert closest > 1/3 and drift < 1e-5
    for _ in range(steps):
        j, z = step(j, z, -dt)
    assert abs(j-j0)+abs(z-0.5) < 1e-8
    print("step, nearest offset, relative energy drift, round trip",
          dt, closest, drift, abs(j-j0)+abs(z-0.5))
