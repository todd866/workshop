"""Exact shell geometry and outer-band fit, plus floating-point parity readout.
Run with python3 clock_gate_bands.py. Coefficients in increasing powers.
"""
from fractions import Fraction as Q
from math import pi, exp, log

BASES = (2, 4, 8, 10)


def mul(a, b):
    c = [Q(0)] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i+j] += u*v
    return c


def fourth(a):
    s = mul(a, a)
    return mul(s, s)


def integral(a, lo, hi):
    return sum(c * Q(hi**n-lo**n, n) for n, c in enumerate(a, 1))


def terms(b):
    # Each term contributes (x-k)_+^2 (u+v*x).
    return ((b, b*b, 2*b), (b+1, -2*(b*b-2*b-3), -4*b),
            (b+2, b*(b-4), 2*b))


def j(b, x):
    return sum(max(0, x-k)**2 * (u+v*x) for k, u, v in terms(b)) * Q(1, 6)


def independent(b, x):
    # Integrate 4*r*s over the square of allowed radial distances
    # intersected with r+s >= b. The other triangle condition is automatic.
    hi = x/2
    lo = max(Q(0), hi-1)
    t = max(lo, b-hi)
    if t >= hi:
        return Q(0)
    cut = min(hi, max(t, b-lo))

    def primitive(r):
        return (hi**2-b*b)*r**2 + Q(4*b, 3)*r**3 - r**4/2

    return primitive(cut)-primitive(t)+(hi**2-lo**2)*(hi**2-cut**2)


def readings(w, lo=0, hi=12):
    def at(b):
        total = Q(0)
        for k, u, v in terms(b):
            if k < hi:
                poly = mul(w, mul([k*k, -2*k, 1], [u, v]))
                total += integral(poly, max(k, lo), hi)
        return total/6
    return tuple(at(b) for b in BASES)


def bands(z):
    return tuple(x-y for x, y in zip(z, z[1:]))


def add(z, w):
    return tuple(x+y for x, y in zip(z, w))


UNIT = bands(readings([1]))


def fit(observed):
    a, b, c = observed
    assert min(observed) > 0
    sign = c*UNIT[0]-a*UNIT[2]
    if not sign:
        d = 1 - a*UNIT[1]/(b*UNIT[0])
        return d, d, False

    def ramp(z):
        w = fourth([-z, 1])
        return bands(readings(w, max(2, z), 12) if sign > 0 else readings(w, 2, min(12, z)))

    def err(abc):
        return a*abc[2] - c*abc[0]

    lo, hi = (Q(-16), Q(6)) if sign > 0 else (Q(8), Q(16))
    while err(ramp(lo)) > 0:
        lo *= 2
    while err(ramp(hi)) < 0:
        hi *= 2
    assert err(ramp(lo)) <= 0 <= err(ramp(hi))
    for _ in range(48):
        mid = (lo+hi)/2
        if err(ramp(mid)) < 0:
            lo = mid
        else:
            hi = mid
    # Each separate band is monotone in z. Bracket numerator and denominator
    # independently. No floating point decisions, no extrapolation at the root.
    left, right = ramp(lo), ramp(hi)
    assert err(left) <= 0 <= err(right)
    low, high = (right, left) if sign > 0 else (left, right)
    assert low[0] > 0
    return 1-a*high[1]/(b*low[0]), 1-a*low[1]/(b*high[0]), 2 < lo and hi < 12


def single(w):
    # V in units of pi/12.
    return integral(mul(w, [0, 0, 0, 1]), 0, 12) - integral(mul(w, [-8, 12, -6, 1]), 2, 12)


def run():
    checks = 0
    for b in BASES:
        for i in range(16*32+1):
            x = Q(i, 32)
            assert j(b, x) == independent(b, x)
            if x >= b+2:
                assert j(b, x) == (x-1)**2
            checks += 1
    print("Independent radial checks:", checks, "  unit bands:", *UNIT)

    # From R onwards use density r^-4 on each [r,2r). Sum infinitely many
    # such intervals using the geometric series for each inverse power.
    R = Q(16)

    def tail(k):
        return 1/(R**k * (1-Q(1, 2**k)))

    old = Q(7, 3)*tail(1) - 3*tail(2) + tail(3)
    old_v = 14*tail(1) - 18*tail(2) + 8*tail(3)
    for n in range(12):
        r = R*2**n
        assert integral([0, 0, 0, r**-4], r, 2*r) == Q(15, 4)
        assert readings([r**-4], r, 2*r) == (Q(7, 3)/r-3/r**2+1/r**3,)*4
        assert integral([8, -12, 6], r, 2*r)/r**4 == 14/r-18/r**2+8/r**3
    print("Each old octave adds 15/4 to full past mass in units of pi/12")
    print("Infinite tail in window: V/(pi/12) =", old_v, " shared Z =", old)
    # Vary the intervening rate on [12,16].
    extra = add(readings([Q(1, 3), Q(1, 14)], 12, R), (old,)*4)
    extra_v = integral(mul([Q(1, 3), Q(1, 14)], [8, -12, 6]), 12, R)+old_v
    assert bands(extra) == (0, 0, 0)
    print("Profile                 min and max relative residual (rounded)   clipped fit")
    # F = 1 + s*y + k*y^2, y=(x-7)/5. All profiles positive on [0,12].
    for name, s, k in [
        ("constant", 0, 0), ("affine increasing", Q(1, 4), 0),
        ("affine decreasing", -Q(1, 2), 0), ("convex", 0, Q(1, 10)),
        ("concave", 0, -Q(1, 10)), ("convex tilted", -Q(2, 5), Q(1, 10)),
        ("concave tilted", Q(1, 5), -Q(1, 10)),
        ("steep increasing", 2, Q(11, 10)), ("steep decreasing", -2, Q(11, 10))]:
        s, k = Q(s), Q(k)
        f = [1-7*s/5+49*k/25, s/5-14*k/25, k/25]
        points = [Q(0), Q(12)]
        if k > 0:
            points.append(7-5*s/(2*k))
        assert min(f[0]+f[1]*x+f[2]*x**2 for x in points) > 0
        w = fourth(f)
        z = readings(w)
        z_old = add(z, extra)
        assert bands(z_old) == bands(z)
        low, high, clipped = fit(bands(z_old))
        assert low <= high and high-low < Q(1, 10**9)
        assert (high < 0 if k > 0 else low > 0 if k < 0 else low <= 0 <= high)
        if name.startswith("steep"):
            assert clipped
        print(f"{name:22} {float(low):+15.10f} {float(high):+15.10f}          {clipped}")
        # Independently check log inversion of parity moments at finite intensity.
        scale = 1/float(single(w)+extra_v)
        v = pi/12
        m = exp(-2*v)
        for b, obs in zip(BASES, z_old):
            common = pi*scale*float(obs)/(4*b)
            assert 0 < common < v
            corr = exp(-4*(v-common))
            recovered = b*(log(corr)-2*log(m))/pi
            assert abs(recovered-scale*float(obs)) < 1e-14
    print("Parity inversions: 36. Exact residual signs and old-signal cancellations passed.")


if __name__ == "__main__":
    run()
