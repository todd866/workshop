"""Independent integrations of a compact homogeneous core prior to shell contact.

Requires only Python 3. The first calculation uses the scalar as coordinate,
the second proper time. At h=1 the direct signal cancels at second order.
"""
from math import exp, log, log1p, sqrt, pi, sin
from cmath import exp as cexp


def rk4(rhs, t, state, step):
    def shifted(deriv, dt):
        return tuple(y + dt*f for y, f in zip(state, deriv))
    a = rhs(t, state)
    b = rhs(t+step/2, shifted(a, step/2))
    c = rhs(t+step/2, shifted(b, step/2))
    d = rhs(t+step, shifted(c, step))
    return tuple(y + step/6*(fa+2*(fb+fc)+fd)
                 for y, fa, fb, fc, fd in zip(state, a, b, c, d))


def expansion(x, v):
    # H/h and H/h−1. Rationalise to preserve a tiny initial surplus.
    w = sqrt((1-x)**3*(1+3*x)+6*v*v)
    D = (6*(v*v-x*x) + x**3*(8-3*x))/(w+1)
    return w, D


def by_field(h, g, step):
    # s=log(1+x/g), y=v/(x+g), N=log(a).
    # J=integral (H/h−1)/a dt. At h=1 integrate J+Q2/a.
    def rhs(s, state):
        y, N, _, _ = state
        u = g*exp(s)
        x, v = u-g, u*y
        w, D = expansion(x, v)
        source = D
        if h == 1:
            source = 10*x**3-4.5*x**4-D*D/2+D*(12*x*v+6*x*x)
        return x*(1-x)**2/v-3*h*w-y, h*w/y, exp(-N)*source/y, 1/y
    s, end = 0., log1p(1/g)
    state = (1., 0., 0., 0.)
    while s < end:
        y = state[0]
        assert y > 0
        dt = min(step, step*y, end-s)
        state = rk4(rhs, s, state, dt)
        s += dt
    y, N, J, T = state
    v = (1+g)*y
    if h == 1:
        J += (3*v+6)*exp(-N)
    return v, N, J, T


def by_time(h, g, step):
    # Evolve v and H independently, check the constraint at the endpoint.
    def rhs(t, state):
        x, v, H, _, b, _ = state
        return v, x*max(0., 1-x)**2-3*H*v, -18*h*h*v*v, H, -H*b, b
    start = (0., g, h*sqrt(1+6*g*g), 0., 1., 0.)
    t = 0.
    while True:
        nxt = rk4(rhs, t, start, step)
        if nxt[0] >= 1:
            break
        start = nxt
        t += step
        assert t < 2000
    l, r = 0., step
    for _ in range(48):
        mid = (l+r)/2
        if rk4(rhs, t, start, mid)[0] < 1:
            l = mid
        else:
            r = mid
    _, v, H, N, b, eta = rk4(rhs, t, start, r)
    assert abs(H-sqrt(6)*h*v) < 2e-7
    assert abs(b*exp(N)-1) < 2e-7
    return v, N, (1-b)/h-eta, t+r


def summarize(h, g, result):
    v, N, J, T = result
    h_end = sqrt(6)*h*v
    assert h_end >= h*exp(-3*sqrt(6)*h)*(1-1e-9)
    z = h_end*(1/h+exp(N)*J)
    def phase(hR):
        budget = z + h_end*exp(N)*(hR-1)/h
        return log1p(2*budget)/(2*sqrt(6)*h) if budget > 0 else 0.
    return T, N, h_end, z, phase(0.9), phase(1.), phase(1.1)


def readout(g, spread):
    # Two equal amplitudes. Interfere the kicked states in a fixed basis.
    def plus_probability(sign):
        angle = sign*g*spread
        return abs((cexp(1j*angle)+1j*cexp(-1j*angle))/2)**2
    contrast = plus_probability(1)-plus_probability(-1)
    assert abs(contrast-sin(2*g*spread)) < 1e-13
    assert abs(contrast) <= 2*g*spread + 1e-14
    return (1-contrast)/2


def report():
    print("h   g      T*        N*         H*         Zcritical    extra phase at hR=0.9, 1, 1.1")
    print("Zero extra phase means the protected region ends by plateau entry.")
    for h in (.5, .9, 1., 1.1):
        rows = []
        for p in (2, 4, 8, 12, 16):
            g = 10.**(-p)
            a = by_field(h, g, 0.004)
            b = by_field(h, g, 0.002)
            s, r = summarize(h, g, a), summarize(h, g, b)
            print(f"{h:3.1f} 1e-{p:<2}  {r[0]:8.3f} {r[1]:9.3f} {r[2]:10.6g} {r[3]:13.5g} "
                  f"{r[4]:9.4f} {r[5]:9.4f} {r[6]:9.4f}")
            for x, y in zip(s, r):
                assert abs(x-y) < 1e-6*max(1., abs(y)), (h,g,x,y)
            if p <= 4:
                c = by_time(h, g, 0.001)
                for x, y in zip(b, c):
                    assert abs(x-y) < 1e-6*max(1., abs(y)), (h,g,x,y)
            rows.append(r)
        rate = 2/(sqrt(9*h*h+4)+3*h)
        expected = 1/(2*sqrt(6)*rate)
        observed = (rows[-1][6]-rows[-2][6])/(4*log(10))
        print(f"  hR=1.1 slope per log(1/g) over last four decades: {observed:.6f}, predicted {expected:.6f}")
        assert abs(observed-expected) < 0.001
        assert rows[-1][4] == 0.
        if h == 1:
            g = 1e-16
            ratio = by_field(h, g, 0.002)[2]/g**3
            print(f"  J/g^3 at 1e-16: {ratio:.7f}, limiting coefficient {20/9:.7f}")
            assert abs(ratio-20/9) < 0.001
        assert rows[-1][6] > 2*pi if h >= 1 else rows[-1][6] > 0.
    print("Two-state error at unit spread and at spread pi/(4g)")
    for g in (0.1, 0.01, 1e-4, 1e-8, 1e-16):
        fixed, scaled = readout(g, 1.), readout(g, pi/(4*g))
        assert abs(scaled) < 1e-13
        print(f"{g:.0e} {fixed:.10f} {abs(scaled):.3g}")
    print("Two resolutions, direct proper-time controls, asymptotic and readout checks passed.")


if __name__ == "__main__":
    report()
