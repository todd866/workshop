"""Checks for CLOCK_FRONT.md. Python 3 + NumPy. No fitted parameters."""
import numpy as np


def force(x):
    return x * np.maximum(0.0, 1.0 - np.abs(x))**2


def fuel(x):
    y = np.minimum(np.abs(x), 1.0)
    return y*y*(0.5 - y*(2/3 - y/4))


def simulate(res, sign=1, amp=1e-4, horizon=128):
    # CFL=1. First step is the centred Taylor start. Zero values outside
    # the cone are exact for this stencil. Leave a margin at either end.
    h = 1 / res
    n = (horizon + 2)*res
    x = np.arange(-n, n+1)*h
    shape = np.maximum(0.0, 1.0-x*x)**4
    g = amp*shape*((1+0.8*x) if sign == 1 else x)
    before = np.zeros_like(g)
    now = h*g
    after = np.empty_like(g)
    samples = {}
    stop = horizon*res
    for j in range(1, stop+1):
        after[1:-1] = now[2:]+now[:-2]-before[1:-1] + h*h*force(now[1:-1])
        after[0] = after[-1] = 0.0
        if j in (16*res, 32*res, 64*res, stop):
            assert np.max(np.abs(now[:n-j-res+1])) == 0
            assert np.max(np.abs(now[n+j+res:])) == 0
            speed = (after-before)/(2*h)
            if sign == -1:
                assert np.max(np.abs(now + now[::-1])) < 1e-9
                assert now[n] == 0
            else:
                assert np.min(now) >= -1e-12
                assert np.min(speed[n-res:n+res+1]) > 0
            kinetic = 0.5*h*np.sum(speed**2)
            gradient = np.sum(np.diff(now)**2)/(2*h)
            released = h*np.sum(fuel(now))
            initial = 0.5*h*np.sum(g*g)
            rel = abs(kinetic + gradient - released - initial)/max(released, 1e-15)
            points = slice(n-2*res, n+2*res+1)
            span = np.ptp(now[points])
            ratio = np.ptp(speed[points])/speed[n] if sign == 1 else np.nan
            samples[j//res] = (now[n], speed[n], span, ratio, rel, released)
        before, now, after = now, after, before
    return samples


def report():
    print("Positive asymmetric seed, amplitude 1e-4, fixed patch [-2,2]")
    print("t   phase(0)   rate(0)    span      rate-span/rate(0)   rel.energy.residual    released")
    coarse = simulate(64)
    fine = simulate(128)
    for t, (value, speed, span, ratio, err, release) in fine.items():
        print(f"{t:3d} {value:9.5f} {speed:9.5f} {span:9.5f} {ratio:14.6f} {err:21.3g} {release:15.6f}")
    assert all(fine[t][0] > fine[t//2][0] and 0 < fine[t][1] < fine[t//2][1]
               and fine[t][2] < fine[t//2][2] for t in [32, 64, 128])
    diff = max(abs(fine[t][0]-coarse[t][0]) for t in fine)
    print(f"Max sampled centre change on halving dt and dx: {diff:.6g}")
    print("Odd seed control. Centre fixed at zero. Final phase span on [-2,2]:",
          f"{simulate(64, sign=-1, horizon=32)[32][2]:.5f}")
    assert diff < 0.01
    assert max(row[4] for row in fine.values()) < 0.005


if __name__ == "__main__":
    report()
