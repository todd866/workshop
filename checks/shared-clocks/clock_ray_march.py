"""Permanent nearest-neighbour sliders. Standard Python 3.10+, assertions on."""
from itertools import product
from math import pi, cos, sin, comb, log, exp, sqrt, factorial
from random import Random

A = pi/6
L = pi/2


def count(m):
    return 2*sum(m*comb(m-k, k)//(m-k) for k in range(0, m//2+1, 2))


def minima(m):
    # Test the single-coordinate decrease criterion directly at every corner.
    total = 0
    for s in product((-1, 1), repeat=m):
        def local(i, x):
            return 1-((s[i-1]+x)**2+(x+s[(i+1) % m])**2)/8
        stable = all(local(i, x/2) > local(i, x) for i, x in enumerate(s))
        assert stable == all(x in (s[i-1], s[(i+1) % m]) for i, x in enumerate(s))
        total += stable
    assert count(m) == total
    return total


def energy(a, v):
    x = list(map(sin, a))
    return sum(.5-(x[i-1]+z)**2/8 + v[i]**2/2 for i, z in enumerate(x))


def integrate(a, h, duration):
    m = len(a)
    y = a+[0.]*(2*m)
    hit = [0. if abs(x) >= A else None for x in a]
    E = energy(a, [0.]*m)
    drift = 0.

    def rhs(q):
        v = q[m:2*m]
        x = list(map(sin, q[:m]))
        acc = [cos(q[i])*(2*x[i]+(x[i-1]+x[(i+1) % m]))/4-2*v[i]
               for i in range(m)]
        return v+acc+[2*w*w for w in v]

    for step in range(1, round(duration/h)+1):
        def stage(k, dt):
            return rhs([x+dt*f for x, f in zip(y, k)])
        k1 = rhs(y)
        k2 = stage(k1, h/2)
        k3 = stage(k2, h/2)
        k4 = stage(k3, h)
        y = [x+h*(p+2*q+2*r+s)/6 for x, p, q, r, s in zip(y, k1, k2, k3, k4)]
        for i, x in enumerate(y[:m]):
            if hit[i] is None and abs(x) >= A:
                hit[i] = step*h
        if step % 20 == 0:
            drift = max(drift, abs(energy(y[:m], y[m:2*m])+sum(y[2*m:])-E))
    assert drift < 2e-6, drift
    return y[:m], y[m:2*m], y[2*m:], hit, drift


def trial(m, j, s, h=.05):
    def d(i, k):
        return min(abs(i-k), m-abs(i-k))

    a = [0.]*m
    a[0] = A
    if j:
        a[j] = s*A
    target = [1 if s == 1 or d(i, 0) < d(i, j) else
              -1 if d(i, j) < d(i, 0) else 0 for i in range(m)]
    end, v, work, hit, drift = integrate(a, h, 120)
    for i, sign in enumerate(target):
        depth = min(d(i, 0), d(i, j))
        assert abs(end[i]-L*sign) < 1e-5 and abs(v[i]) < 1e-5
        if sign:
            assert (2/3)*depth*log(2)-h <= hit[i] <= 12*depth+h
        else:
            assert hit[i] is None and work[i] == 0.
        if not j and i:
            assert .25-1e-6 <= work[i] <= .75+1e-6
    walls = sum(target[i-1]*t < 0 for i, t in enumerate(target))
    ties = target.count(0)
    assert walls+ties == (2 if s == -1 else 0)
    price = .5*walls+.75*ties
    assert abs(energy(end, v)-price) < 1e-8
    assert abs(energy(a, [0.]*m)-sum(work)-price) < 2e-6
    return sum(work), max(t for t in hit if t is not None), drift


def full(n, m, h=.04):
    # Evolve all individual angles and velocities independently of the reduction.
    rng = Random(444+n)
    q, v = [], []
    signs = [(-1)**j for j in range(n)]
    def port(row):
        return sum(x*s for x, s in zip(row, signs))
    for i in range(m):
        for out, angle in ((q, L-(A if i == 0 else 0.)), (v, 0.)):
            row = [rng.uniform(-1, 1) for _ in range(n-1)]
            out.extend(row+[port(row)-angle])
    assert len(set(v)) == m*n
    N = n*m
    def outputs(arr):
        return [port(arr[j:j+n]) for j in range(0, N, n)]
    def rhs(y):
        p, u = outputs(y[:N]), outputs(y[N:])
        x = list(map(cos, p))
        torque = [-sin(t)*(2*x[i]+(x[i-1]+x[(i+1) % m]))/4-2*u[i]
                  for i, t in enumerate(p)]
        return y[N:]+[s*f/n for f in torque for s in signs]
    y = q+v
    for _ in range(round(24/h)):
        def stage(k, dt):
            return rhs([x+dt*f for x, f in zip(y, k)])
        k1 = rhs(y)
        k2 = stage(k1, h/2)
        k3 = stage(k2, h/2)
        k4 = stage(k3, h)
        y = [x+h*(p+2*q+2*r+s)/6 for x, p, q, r, s in zip(y, k1, k2, k3, k4)]
    angles, rates, *_ = integrate([A]+[0.]*(m-1), h, 24)
    err = max(abs(L-p-a) for p, a in zip(outputs(y[:N]), angles))
    kernel = max(abs(y[N+i]-v[i]+signs[i % n]*rates[i//n]/n) for i in range(N))
    assert max(err, kernel) < 1e-9
    return max(err, kernel)


if __name__ == "__main__":
    print("Local minima 3..14", [minima(m) for m in range(3, 15)], "64", count(64))
    print("Full rotation errors, 7 populations", [full(n, 7) for n in (4, 8, 16)])
    results = [trial(m, j, s) for m in range(3, 13) for j in range(m//2+1)
               for s in ((1, -1) if j else (1,))]
    print(len(results), "ring trials, largest energy error", max(x[2] for x in results))
    for j in (5, 6):
        for s in (1, -1):
            print("12 sites, gap, sign, (radiated energy, last crossing, ledger error)",
                  j, s, trial(12, j, s, .025))
    for bias in (0., 1e-2, 1e-4, 1e-6, -1e-6, 1e-8, 1e-10):
        a = [A+bias, 0., 0., 0., -A, 0., 0., 0.]
        end, _, _, hit, _ = integrate(a, .04, 180)
        print("Founder perturbation, midpoint time and final angle", bias, hit[2], end[2])
        for i in (2, 6):
            if bias == 0:
                assert hit[i] is None and abs(end[i]) < 1e-12
            else:
                assert end[i]*bias > 1.5*abs(bias)
                if bias > 0:
                    c = exp(-1)*144**(-2)/factorial(4)
                    upper = 1+log(2*A/(c*bias))/(sqrt(1.25)-1)
                    assert log(A/bias) <= hit[i] <= upper+.04
                    fine = integrate(a, .02, 180)[3][i] if i == 2 else hit[i]
                    assert abs(fine-hit[i]) < .041
