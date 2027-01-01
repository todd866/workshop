"""Exact timing checks and numerical relay controls. Python 3.10+."""
from fractions import Fraction as Q
from itertools import combinations
from math import asin, atan, cos, exp, pi, sin, sqrt, tan
from random import Random

from check_ray_copy import A, field, mv, plus, pulse, size, wrap
from check_ray_germ import R, errors, project
from check_ray_tariff import decode, rows, signs

rng = Random(87203)
pairs = list(combinations(range(16), 2))
low, high = Q(309771, 320000), Q(309981, 310000)
scale = 16*pi/21


def endpoint_bounds():
    # A gap d in nominal ranks moves at d+u turns per comparison unit.
    # t is the true tolerated error after accounting for readout error.
    for d in range(1, 16):
        for u in (-Q(5, 21), 0, Q(5, 21)):
            assert (d+u)*Q(21, 16) >= 1
            assert abs((d+u)*high-d)+Q(1, 200) <= Q(61, 250)
    for sign, target in ((1, low), (-1, high)):
        eps = [sign*Q(2*i-15, 126) for i in range(16)]
        assert max(map(abs, eps)) == Q(5, 42)
        tol = Q(61, 250)+sign*Q(1, 200)
        entries = [Q(j-i-tol)/(j-i+eps[j]-eps[i]) for i, j in pairs]
        assert max(entries) == target
    # All endpoint choices for the 16 effective rates, with either
    # extremal common sensor bias. Verify every pair using integer arithmetic.
    for mask in range(65536):
        e = [5 if mask >> j & 1 else -5 for j in range(16)]
        for i, j in pairs:
            d = j-i
            r = 42*d+e[j]-e[i]
            assert r >= 32
            assert abs(r*309981-42*d*310000)*1000 <= 239*42*310000
        assert (42*15+e[-1]-e[0])*309771*1000 <= (15000-249)*42*320000
    print("65536 endpoint vectors, 7864320 pair bounds, both sharp times attained")


def fire(rates, bias):
    # Solve for the first home event after arming, using only wrapped
    # relative advances, in physical port order. The proof excludes earlier
    # aliases. Here the rates and biases are constant within a trial.
    def reading(s):
        return max(abs((rates[i]-rates[j])*s-round((rates[i]-rates[j])*s))+b
                   for (i, j), b in zip(pairs, bias, strict=True))
    assert reading(0) < 1/3 and reading(0.5) >= 1/3
    a, b = 0.96, 1.0
    assert reading(a) > .244 and reading(b) < .244
    for _ in range(46):
        mid = (a+b)/2
        if reading(mid) <= .244:
            b = mid
        else:
            a = mid
    assert float(low)-1e-11 <= b <= float(high)+1e-11
    return b


def flow(r, order, detuning, time):
    # Solution of r' = detuning - sin(order*r) in its original basin.
    lam, c = asin(detuning)/order, sqrt(1-detuning**2)
    y = tan(order*(r-lam)/2)
    f = exp(-order*c*time)
    return lam+2*atan(y*f/(1-detuning*y*(1-f)/c))/order


def relay(mask, data, word):
    taps = decode(mask, data)
    mat = rows(signs(word), taps)
    labels = [pi*(word >> i & 1) for i in range(16)]
    settings = mask | data << 16
    labels += [(pi/2)*((settings >> (2*i)) & 3) for i in range(16)]
    source = field()
    source = plus(source, project([-e for e in errors(source, labels)]))
    times = []
    for _ in range(128):
        x = pulse(source, field(), 32)
        start = errors(x, labels)
        assert size(start[:16]) <= 1.35 and size(start[16:]) <= .2
        z = mv(R, x)
        got = sum((round(t/pi) % 2) << i for i, t in enumerate(z[:16]))
        mem = sum((round(2*t/pi) % 4) << (2*i) for i, t in enumerate(z[16:]))
        assert (got, mem) == (word, settings)
        v = [sum(a*rng.uniform(31/32, 1) for a in row)*2/3 for row in mat]
        rates = [16*w/21 for w in v]
        bias = [rng.uniform(-.005, .005) for _ in pairs]
        s = fire(rates, bias)
        assert abs(fire([-a for a in rates], bias)-s) < 1e-11
        time = scale*s
        times.append(time)
        i, j = rng.choice(pairs)
        gap = abs(v[i]-v[j])
        assert gap >= 1
        omega = 10
        spring = asin(1/gap)/omega
        assert abs(gap**2*sin(omega*spring)**2-1) < 1e-10
        change = [flow(e, 2 if k < 16 else 4, rng.uniform(-.1, .1), time+spring)-e
                  for k, e in enumerate(start)]
        # Each shaft adds half its integrated speed to all four block
        # angles, including during the paired spring motion.
        delta = [w*(time+spring) for w in v]
        correction = (v[i]-v[j])*(sin(omega*spring)/omega-spring)/2
        delta[i] += correction
        delta[j] -= correction
        source = plus(plus(x, project(change)), [d/2 for d in delta]*4)
        end = errors(source, labels)
        assert size(end[:16]) < .25 and size(end[16:]) < .05
    print(len(taps), "inputs: 128 handoffs, times", min(times), max(times))


def rushed():
    # Force a 0.03 radian displacement per occupied entry of one row.
    # atan2(sin(alpha),32+cos(alpha)) = 0.03 at this alpha.
    alpha = .03+asin(32*sin(.03))
    offset = [alpha*a for a in A[0]]
    word = 0xf4c2
    mem = 0xf | (0xec80 << 16)
    labels = [pi*(word >> i & 1) for i in range(16)]
    labels += [(pi/2)*((mem >> (2*i)) & 3) for i in range(16)]
    source = project(labels)
    x = pulse(source, plus(source, offset), 32)
    r = mv(A, x)[0]
    assert abs(r-1.02) < 1e-12
    for t, expect in ((pi/20, 1), (float(low)*scale, 0)):
        y = plus(x, project([flow(r, 2, 0, t)-r]+[0.0]*31))
        z = mv(R, pulse(y, plus(y, offset), 32))
        got = sum((round(a/pi) % 2) << i for i, a in enumerate(z[:16]))
        settings = sum((round(2*a/pi) % 4) << (2*i) for i, a in enumerate(z[16:]))
        assert got == (word ^ expect) and settings == mem
        v = list(map(sum, rows(signs(got), decode(0xf, 0xec80))))
        bad = sum(v[i] == v[j] for i, j in pairs)
        assert (bad > 0) == bool(expect)
        print("delay", t, "second angle", z[0], "bit", expect, "bad pairs", bad)


def single_bit():
    # All 256 consecutive four-input winners and all their one-bit neighbours.
    total = 0
    hist = {}
    def lost(word):
        x = word | (word << 16)
        tags = [(x >> i) & 15 for i in range(16)]
        return sum(tags[i] == tags[j] for i, j in pairs)
    for w in range(65536):
        if lost(w):
            continue
        total += 1
        for j in range(16):
            bad = lost(w ^ (1 << j))
            assert bad > 0
            hist[bad] = hist.get(bad, 0)+1
    assert total == 256
    print("single-bit changes by number of lost pairs", dict(sorted(hist.items())))


if __name__ == "__main__":
    endpoint_bounds()
    for d in (-.1, .1):
        for order, start, tol in ((2, 1.35, .25), (4, .2, .05)):
            for sign in (-1, 1):
                assert abs(flow(sign*start, order, d, float(low)*scale)) < tol
    relay(0xf, 0xec80, 0xf4c2)
    relay(0x7fff, 0x7f00, 0xff)
    rushed()
    single_bit()
