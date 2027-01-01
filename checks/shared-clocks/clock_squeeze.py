"""Finite quantum checks for CLOCK_SQUEEZE.md. Python standard library only."""
from fractions import Fraction as Q
from math import comb, factorial, fsum, isqrt, pi, sqrt

if not __debug__:
    raise RuntimeError("run without -O")

N = 32
masses = [(240+j)/2 for j in range(-N, N+1)]
weights = [Q(comb(2*N, j), 4**N) for j in range(2*N+1)]
signs = [(-1)**j for j in range(2*N+1)]


def packet(z):
    """P=1. z is the initial fraction of raw energy in the zero point."""
    assert 0 < z <= 1
    floors = [z*m/sum(masses) for m in masses]
    w = list(map(float, weights))
    lo, hi = 0.0, 1.0
    for _ in range(72):
        amp = (hi+lo)/2
        p = [sqrt(b*b+(amp*c)**2) for b, c in zip(floors, w)]
        if fsum(p) < 1:
            lo = amp
        else:
            hi = amp
    amp = (lo+hi)/2
    r = [sign*amp*c for sign, c in zip(signs, w)]
    p = [sqrt(b*b+x*x) for b, x in zip(floors, r)]
    assert abs(fsum(p)-1) < 1e-14 and abs(fsum(r)) < 1e-14
    return amp, floors, p, r


def evolve(z, sign, steps):
    """Self-consistent second moments and metric for a product of squeezed states.

    κ=6, ℏ=μ=H0=1. Monitor the independent constraint without projecting.
    """
    _, floors, p0, r0 = packet(z)
    n = len(p0)
    omega = [2*m for m in masses]
    state = [1., 1.] + p0 + [sign*r for r in r0] + [0.]*n

    def slope(y):
        h, b = y[:2]
        p, r, s = y[2:n+2], y[2+n:2+2*n], y[2+2*n:]
        g = -3*h
        return ([-1.5*(fsum(p)+fsum(r))/b, -g*b] +
                [g*x for x in r] +
                [g*x+m*u for x, m, u in zip(p, omega, s)] +
                [-m*x for m, x in zip(omega, r)])

    def add(y, dy, step):
        return [x+step*d for x, d in zip(y, dy)]

    dt = pi/steps
    residual = defect = 0.
    past = []
    for j in range(steps):
        a = slope(state)
        b = slope(add(state, a, dt/2))
        c = slope(add(state, b, dt/2))
        d = slope(add(state, c, dt))
        state = [x+(dt/6)*(k+2*(l+u)+v) for x, k, l, u, v in zip(state, a, b, c, d)]
        if (j+1) % (steps//256) == 0:
            h, B = state[:2]
            p, r, s = state[2:n+2], state[2+n:2+2*n], state[2+2*n:]
            residual = max(residual, abs(B*h*h-fsum(p)))
            defect = max(defect, max(abs(x*x-y*y-u*u-w*w) for x, y, u, w in zip(p,r,s,floors)))
            if j < steps//2:
                past.append(h)
    F = fsum(p)+3*fsum(r)
    var = 2*fsum((x+3*y)**2+8*w*w for x, y, w in zip(p,r,floors))
    return (h, -F/(2*fsum(p)), sqrt(var)/abs(F)), past, residual, defect


def run():
    assert sum(weights) == 1
    for k in range(N+1):
        moment = sum(c*s*(-int(2*m)**2)**k for c,s,m in zip(weights,signs,masses))
        if k < N:
            assert moment == 0
        else:
            assert moment == Q(factorial(2*N), 2**(2*N))
    print("Exact signed moments vanish through index 31, nonzero at index 32.")
    print("z, A, H+, H-, a''/(aH²)+, a''/(aH²)-, relative source noise + and -")
    for z in (0.10, 0.50, 0.75, 0.90, 0.95):
        a = packet(z)[0]
        fine = [evolve(z, s, 32768) for s in (1, -1)]
        (u, up, ru, du), (v, vp, rv, dv) = fine
        gap = max(abs(i-j) for i,j in zip(up, vp))
        print(f"{z:.2f} {a:.7f}  {u[0]:.9f}  {v[0]:.9f}  {u[1]:+.6f}  {v[1]:+.6f}  {u[2]:.5f}  {v[2]:.5f}")
        print(f"  early max |ΔH| {gap:.3g}, constraint {max(ru,rv):.3g}, Casimir {max(du,dv):.3g}")
        assert gap < 1e-8 and max(ru,rv) < 1e-8 and max(du,dv) < 1e-7
        if z == 0.50:
            assert u[1] < 0 < v[1]
            coarse = [evolve(z, s, 16384) for s in (1, -1)]
            shift = max(abs(x-y) for a1,a2 in zip(fine, coarse) for x,y in zip(a1[0],a2[0]))
            print(f"  max endpoint change on doubling steps {shift:.3g}")
            assert shift < 1e-4
        if z == 0.90:
            assert u[1] < 0 and v[1] < 0
    lo, hi = 0., 1.
    for _ in range(55):
        mid = (lo+hi)/2
        if packet(mid)[0] > 1/3:
            lo = mid
        else:
            hi = mid
    print(f"Free alignment threshold A=1/3 at z≈{lo:.9f} (not the coupled threshold)")


def amplitude_bracket(z, lower, upper):
    """Enclose the positive normalization by integer square-root arithmetic."""
    def enclosure(a):
        scale = 10**18
        s = 0
        for i, b in enumerate(weights):
            nu = z*(208+i)/15600
            rad = nu**2+(a*b)**2
            s += isqrt(rad.numerator*scale**2//rad.denominator)
        return Q(s, scale), Q(s+65, scale)
    assert enclosure(lower)[1] < 1 < enclosure(upper)[0]


def certified():
    e = Q(3,208)
    amplitude_bracket(Q(1,2), Q(627,1000), Q(628,1000))
    amplitude_bracket(Q(19,20), Q(1,10), Q(19,100))
    assert 1+29*e < 3*Q(627,1000)
    assert 3*Q(19,100) < 1-29*e
    # The free root is bracketed by the sign of normalization at A=1/3.
    amplitude_bracket(Q(81191,100000), Q(1,3), Q(34,100))
    amplitude_bracket(Q(81192,100000), Q(33,100), Q(1,3))
    print("Exact energy brackets: z=1/2 gives opposite signs, z=19/20 gives two decelerations.")
    print("Free threshold strictly between 0.81191 and 0.81192.")


def wick_checks():
    """Rational two-mode squeezing, unequal frequencies and thermal factors."""
    count = 0
    for a in [Q(1), Q(3,2), Q(2), Q(3), Q(5), Q(9)]:
        c, s = (a+1/a)/2, (a-1/a)/2
        L = [[c,0,s,0],[0,c,0,-s],[s,0,c,0],[0,-s,0,c]]
        for b in [Q(1), Q(3,2), Q(2), Q(3), Q(5)]:
            for d in [Q(1), Q(2), Q(4)]:
                for f in [1, 2, 4]:
                    for h in [1, 3]:
                        scale = [b,1/b,f*d,f/d]
                        S = [[scale[i]*scale[j]*sum(L[i][k]*L[j][k]*
                              (h if k < 2 else 1) for k in range(4))/2
                              for j in range(4)] for i in range(4)]
                        D = [-2,4,-2,4]
                        P = sum(S[i][i] for i in range(4))
                        F = sum(D[i]*S[i][i] for i in range(4))
                        trsq = sum(D[i]*D[j]*S[i][j]**2 for i in range(4) for j in range(4))
                        var = 2*trsq + 8*(1+f**4)
                        assert var >= F*F+32
                        if F < 0:
                            assert P*var/(2*F*F) > Q(349868,100000)
                            count += 1
    print(f"540 exact two-mode Gaussian covariance checks, {count} with accelerating means.")


def casimir():
    """Polynomial basis: a x^n=n x^(n−1) and a† x^n=x^(n+1). No truncation."""
    def op(v, kind):
        out = {}
        def add(n, value):
            out[n] = out.get(n, 0)+value
        for n, x in v.items():
            if kind == "P":
                add(n, (2*n+1)*x)
            else:
                if n >= 2:
                    add(n-2, -n*(n-1)*x if kind == "R" else n*(n-1)*x)
                add(n+2, -x)
        return out

    for n in range(101):
        p, r, si = [op(op({n: 1}, kind), kind) for kind in ("P", "R", "S/i")]
        for j in set(p) | set(r) | set(si):
            assert p.get(j,0)-r.get(j,0)+si.get(j,0) == (-3 if n == j else 0)
    print("101 exact number-basis tests of the noncommutative identity.")


if __name__ == "__main__":
    certified()
    wick_checks()
    casimir()
    run()
