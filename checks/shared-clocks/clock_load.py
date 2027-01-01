"""Direct gradient checks and illustrative homogeneous integrations, 8 pi G = m = 1."""
from fractions import Fraction as F
from math import sqrt
from itertools import product


def algebra():
    count = 0
    for s, v, d, e in product(range(1, 6), range(-7, 8), (F(1, 2), F(1, 5)), (0, 1)):
        for f in (d/s**2, d/(e+s*s+v*v)):
            a, b, c = 1-f*v*v, f*v*s, 1-f*s*s
            z = 1-f*(s*s+v*v)
            assert a*c-b*b == z and a+c == 1+z
            assert a*s+b*v == s and b*s+c*v == v
            assert a*v-b*s == z*v and b*v-c*s == -z*s
            count += 1
        assert 1-d <= z < 1
    print(f"{count} rational principal matrices OK")


def trial(ratio, dt):
    s = 0.1
    def rhs(state):
        b, x, y = state
        db = sqrt(1.5*(s*s+x*x+y*y))
        return db, y+db*x/b, -x

    def step(u, k, h):
        return tuple(x+h*y for x, y in zip(u, k))

    state = (1., s*ratio, 0.)
    initial = sqrt((s*s+(s*ratio)**2)/6)
    assert initial < 1/3
    for j in range(1, int(2000/dt)+1):
        b0, x0, y0 = state
        a = rhs(state)
        b = rhs(step(state, a, dt/2))
        c = rhs(step(state, b, dt/2))
        d = rhs(step(state, c, dt))
        inc = [(i+2*j2+2*k+l)/6 for i, j2, k, l in zip(a, b, c, d)]
        state = step(state, inc, dt)
        vol, x, y = state
        assert vol > b0 and x*x+y*y+1e-10 >= x0*x0+y0*y0
        assert rhs(state)[0]/(3*vol) <= initial+1e-10
        if abs(y) > s:
            t = (j-1+(s-abs(y0))/(abs(y)-abs(y0)))*dt
            return t, vol**(1/3)
    raise AssertionError("no transition in window")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    algebra()
    for r in (2., 1., 0.5, 0.2):
        t, _ = trial(r, 0.01)
        fine, scale = trial(r, 0.005)
        assert abs(fine-t) < 0.001
        print(f"initial amplitude ratio {r:.1f}, first zero at mt ~{fine:.5f}, "
              f"a ~{scale:.4f}, time change on halving step {abs(fine-t):.3g}")
