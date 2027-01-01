"""Exact leaf-coordinate checks for CLOCK_RAY_STAMP.md. Python 3.10+, no dependencies."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, cos, pi, sin, sqrt
from random import Random

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def reflect(v, normal, inverse_mass):
    raised = [x*y for x, y in zip(normal, inverse_mass, strict=True)]
    k = 2 * dot(v, normal) / dot(normal, raised)
    return [x-k*y for x, y in zip(v, raised, strict=True)]


def test(g, v, u, x, offset):
    n = len(g)
    z = [0]*n
    # One slider of inertia 1/n followed by the donor and two unit-inertia banks.
    inv = [n] + [1]*(3*n)
    start = [u] + v + z + z
    h = [1] + [-a for a in g] + [-a for a in g] + z
    k = [1] + g + z + [-a for a in g]
    assert dot(g, v) == 0 and sum(g) == 0
    mid = reflect(start, h, inv)
    out = reflect(mid, k, inv)
    for vel in (mid, out):
        assert sum(a*a/m for a, m in zip(vel, inv, strict=True)) == u*u/n + dot(v, v)
    assert reflect(reflect(out, k, inv), h, inv) == start
    assert out[1:n+1] == v and out[0] == -u/3
    assert dot(k, mid) == u
    # The rack is on S + D - B in turns, with offset measured in pitches.
    sense = 1 if u > 0 else -1
    gap = sense * ((sense * (offset - 2*x*2048)) % 1) / 2048
    assert 0 < gap / u
    t = gap / dot(k, mid)
    assert (2048*(2*x+t*dot(k, mid)) - offset) % 1 == 0
    assert t*dot(g, mid[1:n+1]) == 2*gap/3
    p = 2*u/(3*n)
    for w in (out[1+n:1+2*n], out[1+2*n:]):
        assert dot(w, w) == Q(4, 9)*u*u/n
        assert w == [p*a for a in g]
        for e in (-abs(p)*Q(999, 1000), abs(p)*Q(999, 1000)):
            assert [sense*(1 if a+e > 0 else -1) for a in w] == g
        # Adversarial errors at equality can erase the entire assignment.
        assert max(map(abs, w)) == abs(p)
        assert all(a + (-a) == 0 for a in w)
    bad = reflect(mid, [1]+[-a for a in g]+z+g, inv)
    assert dot(g, bad[1:1+n]) == 4*u/9


def main():
    rng = Random(704)
    count = 0
    for n in (4, 6, 8, 10, 40):
        cases = (combinations(range(n), n//2) if n < 40 else
                 (rng.sample(range(n), n//2) for _ in range(128)))
        for indices in cases:
            g = [1 if i in indices else -1 for i in range(n)]
            raw = [Q(rng.randrange(1000, 2000), 1000) for _ in g]
            v = [r - a*dot(g, raw)/n for a, r in zip(g, raw, strict=True)]
            for sense in (1, -1):
                test(g, v, sense*Q(7, 50), Q(count % 101, 101), Q(1, 103))
                count += 1
    assert count == 2*(sum(comb(n, n//2) for n in (4, 6, 8, 10)) + 128)
    assert comb(40, 20)//2 == 68923264410
    cap = Q(1, 4000)
    assert Q(9, 8)*40*Q(1, 180000) == cap
    a, b = Q(44, 7)*2/3/2048, Q(44, 7)/512
    assert (1-a*a/6)*(1-b*b/12) > 1-Q(1, 65536)
    for l in (Q(1, 4), Q(27, 100)):
        cost = Q(1, 200) + Q(1, 2048) + cap
        assert l*Q(9, 64)*Q(9, 50)-cost > Q(1, 2000)
        assert (1-l)*Q(7, 8)*Q(17, 256)-l*Q(17, 128)-cost > Q(1, 2000)
    for stops in (1, 2, 2048):
        h = 4*pi/(3*stops)
        m = 8192
        measured = sum(sin(h*(i+.5)/m) for i in range(m))/m
        assert abs(measured - (1-cos(h))/h) < 1e-8
        avg = sum(cos(h*(i+.5)/m) for i in range(m))/m
        assert abs(avg - sin(h)/h) < 1e-8
        assert (avg < 0) == (stops == 1)
    print(f"{count} full contact pairs and inverses, both polarities, n up to 40")
    print(f"40-wheel noise radius {sqrt(1/180000):.10f}, phase and contest checks passed")


if __name__ == "__main__":
    main()
