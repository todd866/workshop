"""Numerical checks for CLOCK_ROOT.md. Python 3.10+, standard library only."""
from collections import defaultdict
from cmath import exp as cexp
from itertools import product
from math import comb, exp, isqrt, log, pi, sqrt


def spin_checks(n):
    """Integer-valued fourth-root twirl. Density scaled by 2^n."""
    rho = {}
    for sign in (-1, 1):
        mat = defaultdict(int)
        for b in product((0, 1), repeat=n - 2):
            eta = sign * (-1)**sum(b)
            for i, j, k, l in product((0, 1), repeat=4):
                phases = sum(1j**((u*(i+j-k-l)) % 4) for u in range(4))
                val = eta**(j+l) * phases / 4
                assert val in (-1, 0, 1)
                if val:
                    a, c = (i, j)+b, (k, l)+b
                    assert sum(a) == sum(c)
                    mat[a, c] = int(val.real)
        assert all(mat[a, a] == 1 for a in product((0, 1), repeat=n))
        for j in range(n):
            traced = defaultdict(int)
            for (a, c), v in mat.items():
                if a[j] == c[j]:
                    traced[a[:j]+a[j+1:], c[:j]+c[j+1:]] += v
            assert all(v == (2 if a == c else 0) for (a, c), v in traced.items())
        rho[sign] = mat
    assert rho[1] != rho[-1]


def energy(state, weights):
    # Each index is half the oscillator occupation.
    return sum(v*(4*k+1) for v, k in zip(weights, state))


def jet(initial, weights, alpha, affine):
    """Successive derivatives of one ket column. No upper truncation."""
    columns = [{initial: 1}]
    for r in range(4):
        new = defaultdict(complex)
        for a, v in columns[r].items():
            for j, k in enumerate(a):
                for step in (1, -1):
                    if k+step < 0:
                        continue
                    h = 2*max(k, k+step)
                    dest = a[:j]+(k+step,)+a[j+1:]
                    new[dest] += step*sqrt(h*(h-1))*v/4
        for s in range(r+1):
            for a, v in columns[s].items():
                p = energy(a, weights)
                phase = (1+p/5) if affine else sqrt(p)
                new[a] -= 1j*alpha*phase*comb(r, s)*v/2**(r-s)
        columns.append(new)
    return columns


def cross(b, weights, alpha, affine):
    left = jet((0, 1)+b, weights, alpha, affine)
    right = jet((1, 0)+b, weights, alpha, affine)
    return [sum(comb(r, s)*v.conjugate()*energy(a, weights)
                * right[r-s].get(a, 0)
                for s in range(r+1) for a, v in left[s].items()).real
            for r in range(5)]


def check_jets(n, affine):
    alpha = 1.37
    weights = (1.2, 1.2)+tuple(0.8+0.17*j for j in range(n-2))
    totals = [0.0]*5
    target = 0.0
    for b in product((0, 1), repeat=n-2):
        factor = (-1)**sum(b)/2**(n-2)
        p, d = energy((0, 0)+b, weights), 4*weights[0]
        observed = cross(b, weights, alpha, affine)
        gap = (sqrt(p+d)-sqrt(p))**2 - (sqrt(p+2*d)-sqrt(p+d))**2
        expected = 0 if affine else alpha**2*weights[0]*gap
        assert max(map(abs, observed[:4])) < 1e-9
        assert abs(observed[4]-expected) < 1e-9
        for i, v in enumerate(observed):
            totals[i] += factor*v
        target += factor*expected
    assert abs(totals[4]-target) < 1e-9
    if not affine:
        assert target > 0
        print(f"{n} fields  fourth derivative {totals[4]:.10g}  "
              f"max discrepancy {max(*map(abs, totals[:4]), abs(totals[4]-target)):.2g}")


def contrast_bounds(n):
    """Integer enclosure for equal weights ν=α=1, d=4."""
    scale = 10**80
    low = high = 0
    for k in range(n-1):
        p = n+4*k
        c = comb(n-2, k)*(-1)**k
        a = isqrt((p+4)*(p+8)*scale**2)
        b = isqrt(p*(p+4)*scale**2)
        z = -8*scale+2*(a-b)
        low += c*z-2*abs(c)
        high += c*z+2*abs(c)
    assert 0 < low <= high and (high-low)*10**20 < low
    return low/(scale*2**(n-2))


Q = 2*sqrt(3)-1-sqrt(5)
NOMINAL = pi/Q  # lambda times tau at the end
SPAN = 2*log(21/20)


def bell(angle, cutoff, steps, affine=False, vacuum=False):
    """RK4 in the interaction picture, retaining even occupations up to 2*cutoff total."""
    states = [(i, k-i) for k in range(cutoff+1) for i in range(k+1)]
    index = {s: a for a, s in enumerate(states)}
    levels = [(1+(sqrt(3)-1)*(i+j) if affine else sqrt(1+2*(i+j)))
              for i, j in states]
    edges = []
    for a, (i, j) in enumerate(states):
        if i+j < cutoff:
            for k, s in [(i, (i+1, j)), (j, (i, j+1))]:
                b = index[s]
                edges.append((a, b, sqrt((2*k+1)*(2*k+2))/4))

    def deriv(x, v):
        t = 20*angle*(exp(x/2)-1)
        phase = [cexp(1j*t*u) for u in levels]
        ans = [0j]*len(v)
        for a, b, w in edges:
            c = w*phase[b]*phase[a].conjugate()
            ans[b] += c*v[a]
            ans[a] -= c.conjugate()*v[b]
        return ans

    def add(v, scale, k):
        return [a+scale*b for a, b in zip(v, k)]

    span = 1/128 if vacuum else SPAN
    h = span/steps
    v = [0.5 if max(s) <= 1 else 0 for s in states]
    if vacuum:
        v = [1.0]+[0.0]*(len(states)-1)
    for m in range(steps):
        x = m*h
        u = deriv(x, v)
        z = deriv(x+h/2, add(v, h/2, u))
        w = deriv(x+h/2, add(v, h/2, z))
        y = deriv(x+h, add(v, h, w))
        v = [a+h/6*(b+2*c+2*d+e) for a, b, c, d, e in zip(v, u, z, w, y)]
    assert abs(sum(abs(a)**2 for a in v)-1) < 1e-9
    if vacuum:
        t = 20*angle*(exp(span/2)-1)
        psi = {s: a*cexp(-1j*t*w) for s, a, w in zip(states, v, levels)}
        return abs(psi[0, 0]*psi[1, 1]-psi[0, 1]*psi[1, 0])
    leakage = sum(abs(a)**2 for s, a in zip(states, v) if max(s) > 1)

    def fidelity(ref):
        overlap = 0j
        for i, j in product(range(2), repeat=2):
            a = index[i, j]
            local = 1+(i+j)*(sqrt(3)-1)
            overlap += (-1)**(i*j)*cexp(1j*(ref*local-angle*levels[a]))*v[a]/2
        return abs(overlap)**2

    return fidelity(angle), fidelity(NOMINAL), leakage


def vacuum_jets():
    # Coordinates are half-occupations. Compute the minor's derivatives directly.
    pairs = 0
    worst = 0.
    for n in range(2, 8):
        weights = tuple(0.8+0.17*i for i in range(n))
        alpha = 1.37
        p = sum(weights)
        for affine in (False, True):
            columns = jet((0,)*n, weights, alpha, affine)

            def coeff(k, *bits):
                return columns[k].get(tuple(int(i in bits) for i in range(n)), 0.)

            for i in range(n):
                for j in range(i):
                    derivs = [sum(comb(r, s)*(
                        coeff(s)*coeff(r-s, i, j)-coeff(s, i)*coeff(r-s, j))
                        for s in range(r+1)) for r in range(4)]
                    d, e = 4*weights[i], 4*weights[j]
                    gap = sqrt(p+d)+sqrt(p+e)-sqrt(p)-sqrt(p+d+e)
                    expected = 0 if affine else 1j*alpha*gap/4
                    worst = max(worst, *map(abs, derivs[:3]), abs(derivs[3]-expected))
                    if not affine:
                        assert derivs[3].imag > 0
                        pairs += 1
    assert worst < 1e-10
    print(f"Vacuum minors: {pairs} pairs and affine controls, max jet error {worst:.2g}")


def vacuum_check():
    lam, x = 64, 1/128
    assert x <= lam/8000 and lam*x <= .5
    lower = lam*x**3/250
    vals = [bell(lam/10, k, s, vacuum=True) for k, s in [(6, 64), (10, 128)]]
    ctrl = bell(lam/10, 10, 128, affine=True, vacuum=True)
    assert abs(vals[0]-vals[1]) < 1e-13 and vals[1] > lower and abs(ctrl) < 1e-13
    print(f"Vacuum |minor| {vals[1]:.10g}  lower {lower:.10g}  affine {ctrl:.2g}")


def integrations():
    print("Two species, full norm: calibrated fidelity / fixed fidelity / leakage")
    for tag, t in [("0.90", .9*NOMINAL), ("43π", 4.3*pi), ("1.00", NOMINAL),
                   ("45π", 4.5*pi), ("1.10", 1.1*NOMINAL), ("affine", NOMINAL)]:
        a = bell(t, 8, 256, tag == "affine")
        b = bell(t, 12, 512, tag == "affine")
        drift = max(abs(u-v) for u, v in zip(a, b))
        assert drift < 1e-8
        print(f"{tag:6s} {b[0]:.9f}  {b[1]:.9f}  {b[2]:.9f}  change {drift:.2g}")
        if tag == "affine":
            assert b[0] <= .5+1e-9
        else:
            assert b[1] > .52
            if tag in ("43π", "1.00", "45π"):
                assert b[0] > .97


if __name__ == "__main__":
    for n in range(2, 11):
        spin_checks(n)
    print("Twirl, proper reductions and degeneracy checked for 2..10 fields")
    for n in range(2, 6):
        check_jets(n, False)
        check_jets(n, True)
    print("Affine control passed")
    for n in (2, 3, 4, 8, 16, 32, 64):
        print(f"Equal weights {n:2d}  fourth derivative {contrast_bounds(n):.10g}")
    integrations()
    vacuum_jets()
    vacuum_check()
