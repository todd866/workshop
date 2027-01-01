"""Timing from the two lowest modes. Python 3.10+, standard library only."""
from math import ceil, copysign, exp, fsum, log, pi


def score(k, p, q):
    # p and q are log strengths after dividing out j*a_j.
    return p + (k*k - 1)*(q-p)/3


def bump(x, c):
    s = (abs(x)-c)/(pi/12)
    return 0.0 if abs(s) >= 1 else copysign(exp(1-1/(1-s*s)), x)


def integrate(n, shear, modes):
    # Time in diffusion units νt. Integrate the x equations for g and h_j,
    # excluding transverse heat, added exactly to the log moduli below.
    dx = 2*pi/n
    grid = [dx*i for i in range(-n//2, n//2)]
    g = [bump(x, pi/4) for x in grid]
    f = [bump(x, 7*pi/12) for x in grid]
    assert not any(a*b for a, b in zip(g, f))
    js = (1, 2) + modes
    s = [g] + [f[:] for _ in js]
    steps = ceil(.12/(.36*dx**2))
    dt = .12/steps

    def lap(v):
        return [(v[i-1]+v[(i+1) % n]-2*x)/dx**2 for i, x in enumerate(v)]

    def rhs(state):
        u = state[0]
        return [lap(u)]+[[d-1j*j*shear*vel*z for d, vel, z in zip(lap(v), u, v)]
                         for j, v in zip(js, state[1:])]

    def shift(dr, frac):
        return [[x+frac*dt*y for x, y in zip(row, change)]
                for row, change in zip(s, dr)]

    for step in range(1, steps+1):
        a = rhs(s)
        b = rhs(shift(a, .5))
        c = rhs(shift(b, .5))
        d = rhs(shift(c, 1))
        for row, ar, br, cr, dr in zip(s, a, b, c, d):
            for i, (da, db, dc, dd) in enumerate(zip(ar, br, cr, dr)):
                row[i] += dt*(da+2*db+2*dc+dd)/6
        t = step*dt
        # By parity the mean is imaginary. Avoid a roundoff floor from
        # taking the sum of a large odd real component on the full circle.
        means = [abs(fsum(x.imag for x in v))/(j*n) for j, v in zip(js, s[1:])]
        if all(means):
            yield t, {j: log(u)-j*j*t for j, u in zip(js, means)}
