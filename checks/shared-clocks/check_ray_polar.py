"""RayPolar. Exact timing controls and floating-point phase relay checks."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from math import atan, atan2, cos, exp, factorial, pi, sin, sqrt, tan
from random import Random

K = 16
H = [[(-1)**bin(i & j).count('1') for j in range(K)] for i in range(K)]
R = Random(19603)
PRICE = 1.73


def mul(x):
    return [sum(a*b for a, b in zip(row, x)) for row in H]


def spacing():
    # Integer simplex control. Subtracting staggered offsets preserves strict order.
    total = 0
    for k in range(2, 8):
        for gap in range(1, 6):
            points = 14
            good = {tuple(v-i*(gap-1) for i, v in enumerate(row))
                    for row in combinations(range(points), k)
                    if all(b-a >= gap for a, b in zip(row, row[1:]))}
            slots = max(0, points-(k-1)*(gap-1))
            assert good == set(combinations(range(slots), k))
            assert len(good) == comb(slots, k)
            total += comb(points, k)
    for k in range(2, 101):
        for i in range(101):
            x = Q(i, 100)
            assert 1-k*x <= (1-x)**k <= 1/(1+k*x)
    print(total, "grid spacing checks and 9999 rational probability bounds")


def controls():
    h = Q(13, 50)
    assert Q(19, 10)*(1-h*h) > Q(173, 100) > 1+Q(1, 8)+2*h
    assert Q(173, 100) < 1+Q(1, 4)+2*h  # coarser bound cannot certify v=2
    for i in range(K):
        assert mul(H[i]) == [K*int(i == j) for j in range(K)]
    for a in range(K):
        for b in range(a):
            for t in [Q(i, 20) for i in range(41)]:
                w = [Q(j+1, 100) for j in range(K)]
                w[a] = w[b]+Q(1, 100)
                u = w.copy()
                u[a], u[b] = w[b], w[a]
                for j in (a, b):
                    midpoint = (w[j]+u[j])*t/2
                    assert max(abs(midpoint-z*t) for z in (w[j], u[j])) <= Q(1, 100)
    print("Candidate laws", factorial(K)*2**K, "and 120 two-row ambiguity controls")


def compete(y, features, speed, feature_speed, noise):
    # Analytic integration of the two-arm powers for centred constant offsets.
    def credit(a, v, t):
        if abs(v) < 1e-10:
            return t*cos(a)**2
        return t/2+(sin(2*(a+v*t))-sin(2*a))/(4*v)
    candidates = []
    for i in range(K):
        row = []
        for j in range(K):
            for s in [-1, 1]:
                a = y[i]-s*features[j]+noise()
                v = speed[i]-s*feature_speed[j]
                row.append(((j, s), credit(a, v, 1.9), credit(a, v, 2)))
        candidates.append(row)
    return candidates


def frozen_control():
    z = [0.0]*K
    for rates in (z, [5.0]*K):
        table = compete(z, z, rates, rates, lambda: 0)
        hits = [[key for key, _, c in row if c >= PRICE] for row in table]
        assert all(len(row) == (32 if rates == z else 16) for row in hits)


def relay():
    # Track free differences and the collective angles through noisy phase contacts.
    # The pilot starts after the previous contact's recovery window.
    kappa = 1000
    order = R.sample(range(K), K)
    wiring = [(j, R.choice([-1, 1])) for j in order]
    bits = [R.randrange(2) for _ in range(K)]
    x = [R.uniform(-pi, pi) for _ in range(K)]
    e = [R.uniform(-1.35, 1.35) for _ in range(K)]
    for _ in range(16):
        # Natural x speed zero. These natural y rates need no knowledge of wiring.
        delta = R.sample(range(5, 81, 5), K)
        speed = [16*d/17 for d in delta]
        h = mul(x)
        y0 = [s*h[j]+pi*bits[i]+e[i] for i, (j, s) in enumerate(wiring)]
        # Exact scalar flow for tan(e) over a time of 2.32 before launch.
        after = []
        for d, a in zip(delta, e):
            q = sqrt(kappa*kappa-d*d)
            lo, hi = d/(kappa+q), (kappa+q)/d
            ratio = (tan(a)-lo)/(tan(a)-hi)*exp(-2*q*2.32)
            after.append(atan((lo-ratio*hi)/(1-ratio)))
        assert max(map(abs, after)) < 0.05
        y = [a+2.32*v+(f-g)/17 for a, v, f, g in zip(y0, speed, after, e)]
        feat, rate = [0.0]*K, [0.0]*K
        for i, (j, s) in enumerate(wiring):
            feat[j] = s*(y[i]-pi*bits[i]-after[i])
            rate[j] = s*speed[i]
        # Solve back for the freely moving x, then recover the pilot inputs from x.
        x = [a/K for a in mul(feat)]
        dx = [a/K for a in mul(rate)]
        table = compete(y, mul(x), speed, mul(dx), lambda: R.uniform(-.01, .01))
        learned = []
        for row in table:
            early = [key for key, c, _ in row if c > PRICE]
            late = [key for key, _, c in row if c >= PRICE]
            assert len(early) == 1 and early == late
            learned.extend(early)
        assert learned == wiring
        # A successful local energy transfer at an illustrative delay in [2,4].
        t = R.uniform(2, 4)
        def contact():
            phi = R.uniform(-pi, pi)
            return atan2(sin(phi), 32+cos(phi))
        x = [a+t*v+contact()-contact() for a, v in zip(x, dx)]
        y = [a+t*v+contact()-contact() for a, v in zip(y, speed)]
        h = mul(x)
        z = [y[i]-s*h[j] for i, (j, s) in enumerate(learned)]
        assert [round(a/pi) % 2 for a in z] == bits
        e = [a-b*pi for a, b in zip(z, bits)]
        assert max(map(abs, e)) < 1.35
        wiring = learned


if __name__ == "__main__":
    controls()
    spacing()
    frozen_control()
    for _ in range(32):
        relay()
    print("32 chains x 16 transfers x 512 candidate routes. All correct.")
    print("Frozen and identical-rate controls fail to identify the wiring as expected.")
