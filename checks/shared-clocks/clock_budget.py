"""Two-mode matrix test of the positive-root estimate. Python standard library."""
from math import exp, sqrt, sin, cos, expm1, log1p, pi
from itertools import product


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def scale(k, a):
    return tuple(k*x for x in a)


def det(a):
    x, y, z = a
    return x*z-y*y


def psd(a):
    return a[0] >= -1e-10 and a[2] >= -1e-10 and det(a) >= -1e-9


def root(a):
    x, y, z = a
    d = sqrt(det(a))
    return scale(1/sqrt(x+z+2*d), (x+d, y, z+d))


def evolve(a, dt, state):
    # Omit the scalar part, which only contributes a global phase.
    x, y, z = a
    h = (x-z)/2
    length = sqrt(h*h+y*y)
    c, f = cos(dt*length), -1j*sin(dt*length)/length
    u, v = state
    return c*u+f*(h*u+y*v), c*v+f*(y*u-h*v)


def trial(C, d0, p, span, steps):
    ident = (1, 0, 1)
    # Compress the squares onto oscillator number states 0 and 2.
    U = (3, -sqrt(18), 15)
    W = (3, sqrt(18), 15)
    initial = (sqrt(1-p), 1j*sqrt(p))
    a = b = initial
    E = (1-p)*sqrt(C*C+6)+p*sqrt(C*C+30)-C
    for i in range(steps):
        alpha = (i+0.5)*span/steps
        d = d0*exp(-6*alpha)
        w = scale(exp(4*alpha), W)
        f = add(ident, scale(d/(C*C), w))
        inv = scale(1/det(f), (f[2], -f[1], f[0]))
        base = root(add(scale(C*C, ident), add(U, w)))
        alt = root(add(scale(C*C, inv), add(U, w)))
        diff = add(base, scale(-1, alt))
        assert psd(diff)
        assert psd(add(scale(d, add(base, scale(-C, ident))), scale(-1, diff)))
        a, b = evolve(base, span/steps, a), evolve(alt, span/steps, b)
    loss = abs(a[0]*b[1]-a[1]*b[0])**2
    bound = d0*E*(-expm1(-2*span))/sqrt(1-d0)
    assert 0 <= loss <= bound
    return loss, bound


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    maximum = 0.
    count = 0
    for args in product((4, 12), (0.01, 0.25, 0.75), (0, 0.5, 1), (0.1, 0.5, 1)):
        x, b = trial(*args, 256)
        y, _ = trial(*args, 512)
        maximum = max(maximum, abs(x-y))
        count += 1
    print(f"{count} trajectories at two resolutions, max squared-distance change {maximum:.3g}")
    assert maximum < 1e-5
    print("All midpoint operator inequalities and endpoint bounds passed")
    for t in (10, 100, 1000, 10000):
        # K=1, one bare Hubble cube, 1 percent bare probe energy.
        H = 1/(3*t)
        a = (1.5*t)**(1/3)
        alpha = 0.5*log1p(pi/(2*a*a))
        bound = 0.18*(-expm1(-2*alpha))/sqrt(1-6*H*H)
        print(f"t={t:5d} N ceiling={0.06*a/H:.3f}, trace distance <= {sqrt(bound):.6f}")
