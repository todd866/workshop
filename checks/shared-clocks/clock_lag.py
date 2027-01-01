"""Independent checks of CLOCK_LAG.md. Python standard library only. Run without -O."""

from fractions import Fraction as Q
from math import comb, cos, exp, factorial, fsum, pi, sqrt

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def prod(x, y, k):
    return sum((x[i]*y[k-i] for i in range(k+1)), Q(0))


def direct(weights, order):
    """Ordinary power coefficients in the original scalar equations, κ=6.

    Solve each occupied mode at unit initial velocity. Multiply its quadratic
    stress by the exact weight. H is evolved independently of the constraint.
    """
    assert sum(weights) == 1 and min(weights) >= 0
    modes = [(i, w, [Q(0)], [Q(1)]) for i, w in enumerate(weights) if w]
    H, B = [Q(1)], [Q(1)]
    for k in range(order):
        kinetic = sum(w*prod(v, v, k) for _, w, _, v in modes)
        potential = sum(i*i*w*prod(f, f, k) for i, w, f, _ in modes)
        assert prod(H, H, k) == kinetic + potential
        for i, _, f, v in modes:
            f.append(v[k]/(k+1))
            v.append((-3*prod(H, v, k)-i*i*f[k])/(k+1))
        H.append(-3*kinetic/(k+1))
        B.append(3*prod(H, B, k)/(k+1))
    return H, B


def transport(weights, order):
    """Different evolution: angular quadratures plus volume acceleration.

    Uses no field positions, velocities or H' equation. Compute H=B'/(3B).
    """
    modes = [(i, [w], [w], [Q(0)]) for i, w in enumerate(weights) if w]
    H, B = [], [Q(1), Q(3)]
    for k in range(order):
        H.append(B[k+1]*(k+1)/3 - sum(B[k-j]*H[j] for j in range(k)))
        P = sum(p[k] for _, p, _, _ in modes)
        R = sum(r[k] for _, _, r, _ in modes)
        B.append(Q(9, 2)*(P-R)/((k+1)*(k+2)))
        for i, p, r, s in modes:
            assert prod(p, p, k) == prod(r, r, k) + prod(s, s, k)
            p.append(-3*prod(H, r, k)/(k+1))
            r.append((2*i*s[k]-3*prod(H, p, k))/(k+1))
            s.append(-2*i*r[k]/(k+1))
    return H, B


def exact():
    checks = 0
    for n in range(1, 13):
        # D(t) = 2 sin(t)^(2n). Split its signed cosine series by sign.
        d = [Q((2 if i == 0 else 4)*(-1)**i*comb(2*n, n-i), 4**n)
             for i in range(n+1)]
        for j in range(n+1):
            free = sum(x*(-4*i*i)**j for i, x in enumerate(d))/factorial(2*j)
            assert free == (2 if j == n else 0)
        volumes = []
        order = 2*n + 6
        for sign in (1, -1):
            w = [max(sign*x, Q(0)) for x in d]
            H, B = direct(w, order)
            h, b = transport(w, order)
            assert H[:-1] == h and B == b[:-1]
            checks += len(h) + len(B)
            volumes.append(B)
        delta = [u-v for u, v in zip(*volumes)]
        assert not any(delta[:2*n+2])
        assert delta[2*n+2] == Q(-9, (2*n+1)*(2*n+2))
        if n in (1, 3, 6, 12):
            print(f"N={n:2d} first ΔB power {2*n+2:2d}, coefficient {delta[2*n+2]}")
    print(f"{checks} exact H and B coefficient comparisons in 24 evolutions")
    # Take two identical-energy preparations with mixed initial field and velocity.
    # For a single massive mode r(0) alone misses the sign of its quadrature.
    def jets(x, v):
        assert x*x + v*v == 1
        return Q(1), -3*v*v, -6*v*(-3*v-x)
    plus, minus = (jets(a*Q(3, 5), Q(4, 5)) for a in (1, -1))
    assert plus[:2] == minus[:2] and plus[2]-minus[2] == Q(144, 25)
    print("Mixed initial phase control: H and H' match, ΔH'' = 144/25")


def bump(t):
    c = cos(2*t)
    return exp(1+1/c) if c < 0 else 0.0


def split_cutoff(n, grid=4096):
    """Truncate D. Adjust the constant for D(0)=0 and normalize H(0)=1."""
    samples = [(j*pi/grid, bump(j*pi/grid)) for j in range(grid)]
    d = [0.0] + [2*fsum(value*cos(2*i*t) for t, value in samples)/grid
                 for i in range(1, n+1)]
    d[0] = -fsum(d[1:])
    scale = fsum(abs(c) for c in d)/2
    return [[max(sign*c, 0.0)/scale for c in d] for sign in (1, -1)]


def integrate(weights, steps, q=1):
    """Independent approximate RK4 run of the original nonlinear equations."""
    modes = [(i, sqrt(w)) for i, w in enumerate(weights) if w]
    squared = [(i/q)**2 for i, _ in modes]
    # State stores H, log(a), then the positions and velocities of occupied modes.
    count = len(modes)
    state = [1.0, 0.0] + [0.0]*count + [v for _, v in modes]

    def slope(y):
        h = y[0]
        v = y[2+count:]
        return [-3*fsum(u*u for u in v), h] + v + [
            -3*h*u-mm*x for u, mm, x in zip(v, squared, y[2:2+count])]

    def move(y, dy, dt):
        return [p+dt*q for p, q in zip(y, dy)]

    dt = pi*q/(2*steps)
    readings = []
    residual = 0.0
    for k in range(steps):
        a = slope(state)
        b = slope(move(state, a, dt/2))
        c = slope(move(state, b, dt/2))
        d = slope(move(state, c, dt))
        state = [p+(dt/6)*(q+2*r+2*s+u) for p, q, r, s, u in zip(state, a, b, c, d)]
        if (k+1) % (steps//256) == 0:
            h = state[0]
            energy = fsum(v*v+mm*x*x for v, mm, x in
                          zip(state[2+count:], squared, state[2:2+count]))
            residual = max(residual, abs(h*h-energy))
            pressure = fsum(v*v-mm*x*x for v, mm, x in
                            zip(state[2+count:], squared, state[2:2+count]))
            readings.append((h, -(1+3*pressure/energy)/2, pressure/energy))
    return readings, residual


def numerical():
    print("Smooth gap | finite truncations, sampled H, κ=6, m*=1")
    print("cutoff, max |ΔH| through π/4, ΔH(3π/8), ΔH(π/2), max constraint error")
    for n in (8, 24, 64, 128):
        def run(steps):
            (x, a), (y, b) = [integrate(w, steps) for w in split_cutoff(n)]
            return [i[0]-j[0] for i, j in zip(x, y)], max(a, b)
        values, residual = run(4096)
        early = max(map(abs, values[:128]))
        print(f"{n:3d}  {early:.5g}  {values[191]:+.9f}  {values[-1]:+.9f}  {residual:.3g}")
        assert residual < 1e-9 and values[191] < -0.01
        if n == 128:
            coarse, _ = run(2048)
            shift = max(abs(x-y) for x, y in zip(values, coarse))
            print(f"128 cutoff, max sampled ΔH change on doubling steps: {shift:.3g}")
            assert early < 1e-7 and shift < 1e-8


def translated_copies():
    """Exact circular shifts. This discrete test checks the overlap counts."""
    count = 0
    for width in (1, 2, 7):
        for gap in (3, 6, 15):
            b = width + gap
            for J in (1, 3, 11, 31):
                size = 2*(J+2)*b + 1
                vectors = []
                for sign in (1, -1):
                    h = [0]*size
                    for j in range(J+1):
                        for i in range(width):
                            h[j*b+i] = sign**j * (i+1)**2
                    vectors.append(h)

                def at(h, lag):
                    return sum(v*h[(k+lag) % size] for k, v in enumerate(h))

                u, v = vectors
                for t in range(gap+1):
                    assert at(u, t) == at(v, t)
                    count += 1
                assert at(u, gap+1) != at(v, gap+1)
                assert Q(at(u, b), at(u, 0)) == Q(J, J+1)
                assert Q(at(v, b), at(v, 0)) == Q(-J, J+1)
    print(f"{count} equal early shift checks, 36 first departures and aligned pairs")


def fast_packet():
    """Finite control, D(t) = 2 cos(2 n0 t/q) sin(t/q)^(2N), μ=H0=1."""
    q, n0, n = 2, 240, 32
    assert n0 % 2 == 0 and n0-n > q*q
    d = [Q(0)]*(n0+n+1)
    for j in range(-n, n+1):
        d[n0+j] = Q(2*(-1)**abs(j)*comb(2*n, n-j), 4**n)
    assert sum(d) == 0 and sum(map(abs, d)) == 2
    assert sum((-1)**i*w for i, w in enumerate(d)) == 2
    for k in range(n):
        assert sum(i**(2*k)*w for i, w in enumerate(d)) == 0

    def packet_run(steps):
        (plus, a), (minus, b) = (
            integrate([float(max(0, s*w)) for w in d], steps, q) for s in (1, -1))
        early = max(abs(x[0]-y[0]) for x, y in zip(plus[:128], minus[:128]))
        assert max(a, b) < 1e-7 and early < 1e-8
        assert plus[-1][1] < -1.99 and minus[-1][1] > 0.99
        return plus, minus, early, max(a, b)

    plus, minus, early, residual = packet_run(65536)
    x, y, _, _ = packet_run(32768)
    diff = max(abs(a-b) for i, j in zip(plus+minus, x+y) for a, b in zip(i, j))
    print("Finite high-frequency control | q=2, n0=240, N=32, m=104..136, b=π")
    print(f"32 equal even moments, max sampled |ΔH| through b/2: {early:.4g}")
    for name, history in (("even", plus), ("odd", minus)):
        h, accel, w = history[-1]
        print(f"{name}: H={h:.10f}  p/ρ={w:+.9f}  a''/(aH²)={accel:+.9f}")
    print(f"max constraint error {residual:.3g}, max sample change doubling steps {diff:.3g}")
    assert diff < 1e-5


if __name__ == "__main__":
    exact()
    translated_copies()
    numerical()
    fast_packet()
