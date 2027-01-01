"""Python 3.10+. Exact wiring/selection checks and a numerical funded relay."""
from cmath import exp as cis_exp
from collections import Counter
from itertools import combinations, product
from math import atan, exp, pi, sqrt, tan
from check_ray_copy import A, H, N, errors, field, lift, mv, plus, pulse, rates, size, wrap

T = 81920
fee = 2048
price = 64*32**2 + fee


def routes():
    planes = {}
    matches = Counter()
    count = 0
    for support in combinations(range(16), 4):
        mask = sum(1 << i for i in support)
        count += 16
        for signs in product((-1, 1), repeat=4):
            h = [0]*16
            for i, sign in zip(support, signs):
                h[i] = sign
            col = mv(H, h)
            if any(abs(a) not in (0, 4) for a in col):
                continue
            assert sum(a != 0 for a in col) == 4
            matches[mask] += 1
            if signs == (1, 1, 1, 1):
                planes[mask] = h, [a//4 for a in col]
    assert len(planes) == 140 and set(planes) == set(matches)
    assert set(matches.values()) == {8}
    assert sum(v for m, v in matches.items() if m & 1) == 280
    assert count**2 == 757120*sum(matches.values())
    print("ordered mask pairs", count**2, "matched", sum(matches.values()))
    return planes


def landscape(planes):
    bad = [sum((b & m).bit_count() % 2 for m in planes) for b in range(1 << 16)]
    affine = {sum((c ^ ((a & i).bit_count() % 2)) << i for i in range(16))
              for c in (0, 1) for a in range(16)}
    assert {b for b, n in enumerate(bad) if n == 0} == affine
    traps = {b for b, n in enumerate(bad) if n and
             all(n < bad[b ^ (1 << i)] for i in range(16))}
    assert traps == {a ^ m for a in affine for m in planes}
    assert len(traps) == 1120
    assert all(bad[b ^ (1 << i)] == 67 for b in traps for i in range(16))
    assert [140-bad[b] for b in [15, 7, 3, 1, 0]] == [76, 73, 84, 105, 140]
    assert all(n == 0 or b in traps or any(bad[b ^ (1 << i)] < n for i in range(16))
               for b, n in enumerate(bad))
    print("failures: population count", sorted(Counter(bad).items()))
    print("optimal", len(affine), "strict suboptimal peaks", len(traps))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def response(h, q, x, w, bits, steps):
    # Settled tangent rate w, zero detuning, kappa=tau=1.
    p = [0]*32 + h + [-v for v in h]
    r = [4*v for v in q] + [-4*v for v in q] + [0]*32
    assert [a-b for a, b in zip(p, r)] == mv(zip(*A), h)
    assert size(mv(A, w)) < 1e-11
    omega = dot(p, w)
    assert abs(omega-pi) < 0.2
    e0 = errors(x, bits)
    assert size(e0) < 1.35
    t0 = [tan(v) for v in e0]
    p0, r0 = dot(p, x), dot(r, x)
    shift0 = dot(h, e0)

    def arm(t):
        if t < 0:
            return 0j
        decay = exp(-2*t)
        dz = sum(a*atan(b*decay) for a, b in zip(h, t0)) - shift0
        return (cis_exp(1j*(p0+omega*t+dz/17)) +
                cis_exp(1j*(r0+omega*t-16*dz/17)))/2

    def power(t):
        return abs((arm(t)-arm(t-1))/2)**2

    # Midpoint integration through the transient. At t=22, relative
    # deviations for the delayed arm have decayed by a factor exp(-42).
    start = sum(power((i+0.5)/steps) for i in range(22*steps))/steps
    steady = power(22)
    total = start + steady*(T-22)
    if total < price:
        return None, total
    t = 22 + (price-start)/steady
    assert price <= t <= T
    settled = plus(x, lift([-v for v in e0]))
    return [wrap(a+t*v) for a, v in zip(settled, w)], total


def relay(planes):
    h, q = planes[15]
    p = [0]*32 + h + [-v for v in h]
    direction = plus(p, lift([-v for v in mv(A, p)]))
    x = field()
    bits = [1, 0]*8
    x = plus(x, lift([-v for v in errors(x, bits)]))
    yields = []
    for j in range(32):
        _, raw = rates()
        offset = (pi+0.18*(-1)**j-dot(p, raw))/dot(p, direction)
        w = plus(raw, [offset*v for v in direction])
        assert len(set(w)) == 64
        y, energy = response(h, q, x, w, bits, 64)
        _, fine = response(h, q, x, w, bits, 128)
        assert abs(energy-fine) < 0.001
        assert y is not None and size(errors(y, bits)) < 1e-7
        yields.append(energy)
        c = sqrt((price-fee)/64)
        x = pulse(y, field(), c)
        assert size(errors(x, bits)) < 1.35
    odd = bits.copy()
    odd[0] ^= 1
    z = plus(x, lift([-v for v in errors(x, odd)]))
    assert response(h, q, z, w, odd, 64)[0] is None
    print(f"32 funded transfers, minimum available work {min(yields):.3f}, price {price}")
    # Nearly resonant free arms also pass over a finite budget.
    assert (T-1)*(1-T*1e-8)**2 > price


if __name__ == "__main__":
    found = routes()
    landscape(found)
    relay(found)
