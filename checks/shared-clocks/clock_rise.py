"""Numerical checks of CLOCK_RISE.md. Requires Python 3.10+ and NumPy.
The finite passage theorem does not rely on integration or floating point.
"""
from math import acosh, pi, sqrt
import numpy as np


def state(x):
    c, s = np.cos(x), np.sin(x)
    a,b = c.mean(),s.mean()
    return float(np.hypot(a,b)), b*c-a*s


def height(x):
    z = np.exp(1j*x)
    m = z.mean()
    r = abs(m)
    u = ((z*m.conjugate()/r).imag**2).mean()
    return r+(1+r)*u/(2*(1+r)-u)


def run(x, v, dt, duration, stop=1.0, reverse=False):
    # Kick-drift-kick. Keep the first crossing, not a fitted exponential.
    start = x.copy(),v.copy()
    r,f = state(x)
    energy = (v*v).mean()-r*r
    err = 0.
    hit = None
    peak = r
    n = 0
    for j in range(int(duration/dt)+1):
        old = r
        v = v+(dt/2)*f
        x = x+dt*v
        r,f = state(x)
        v = v+(dt/2)*f
        n += 1
        err = max(err,abs((v*v).mean()-r*r-energy))
        peak = max(peak,r)
        if hit is None and old < 0.25 <= r:
            hit = (j+(0.25-old)/(r-old))*dt
        if r>=stop:
            break
    assert err < 2*dt*dt
    if reverse:
        # Reverse every velocity, evolve for the identical number of steps.
        v = -v
        for _ in range(n):
            v = v+(dt/2)*f
            x = x+dt*v
            _,f = state(x)
            v = v+(dt/2)*f
        assert np.max(abs(x-start[0])) < 5e-8
        assert np.max(abs(v+start[1])) < 5e-8
    return hit,peak


def mask_check(rng):
    # Microscopic free relative velocities need not be small.
    n,d=32,7
    angles = rng.uniform(-pi,pi,(n,d))
    v = rng.normal(0,5,(n,d))
    v -= v.mean(axis=1,keepdims=True)
    x = angles.sum(axis=1)
    w = np.zeros(n)
    dt = 0.01
    for _ in range(600):
        g = state(angles.sum(axis=1))[1][:,None]/d
        f = state(x)[1]
        v += g*(dt/2)
        w += f*(dt/2)
        angles += v*dt
        x += w*dt
        v += state(angles.sum(axis=1))[1][:,None]*(dt/(2*d))
        w += state(x)[1]*(dt/2)
    assert np.max(abs(angles.sum(axis=1)-x))<1e-9
    assert np.max(abs(v.sum(axis=1)-w))<1e-9


def main():
    if not __debug__:
        raise RuntimeError("Checks require normal Python, without -O")
    rng = np.random.default_rng(181027)
    print("Reversed vertex, target r = 1/4. T0 = sqrt(2) acosh(N/8).")
    print("N     r(0)      T        T-T0   change halving dt    warm peak")
    for n in (16,32,64,128,256,512,1024,2048,4096,8192):
        x = np.arange(n)*2*pi/n
        x[0] += pi
        zero = np.zeros(n)
        r = state(x)[0]
        assert abs(r-2/n)<1e-12
        assert abs(height(x)-(r+(1+r)/(3+4*r)))<1e-11
        t0 = sqrt(2)*acosh(n/8)
        h = height(x)
        a,peak = run(x,zero,0.02,t0+8,stop=h+0.01,reverse=True)
        b,peak2 = run(x,zero,0.01,t0+8,stop=h+0.01)
        assert min(peak,peak2)>h and abs(b-t0)<2 and abs(b-a)<0.002
        # Deliberately test a much larger speed spread than the stability
        # estimate guarantees. This is an empirical check only.
        v = rng.normal(size=n)
        v -= v.mean()
        v *= 0.05/np.sqrt((v*v).mean())
        _,warm = run(x,v,0.02,t0+8)
        print(f"{n:<5d} {r:.6f} {b:8.4f} {b-t0:7.4f} {abs(b-a):15.8f} {warm:15.5f}")
    for _ in range(40):
        n = int(rng.integers(10,101))
        x = rng.uniform(-pi,pi,n)
        _,peak = run(x,np.zeros(n),0.01,30,stop=height(x)+0.001)
        assert peak >= height(x)
    mask_check(rng)
    print("40 random cold starts passed. Seven-coordinate reduction and reversals passed.")
    print("Balanced polygon has exactly zero force analytically. Collinear seeds also have zero force.")
    for x in (np.arange(32)*2*pi/32, np.array([0.0,0.0,pi])):
        assert np.max(abs(state(x)[1]))<1e-12


if __name__ == "__main__":
    main()
