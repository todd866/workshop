"""Finite controls and a physical-coordinate test for CLOCK_RAY_SEEK.md."""
from itertools import combinations, product
from collections import Counter
from math import asin, atan, cos, exp, pi, sin, sqrt, tan
from random import Random
from check_ray_copy import H, wrap, mv, size, pulse

rng = Random(20270102)
indices = range(16)
zero = [0]*16
L = 100
T = 81920


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def add(a, b, scale=1):
    return [x+scale*y for x, y in zip(a, b, strict=True)]


def diffs(state, base):
    return add(state[base:base+16], state[base+16:base+32], -1)


def decode(data, threshold):
    return [int(z > threshold)-int(z < -threshold) for z in data]


def masks():
    seen = Counter()
    for t in combinations(indices, 3):
        for signs in product((-1, 1), repeat=3):
            a = zero.copy()
            for i, v in zip(t, signs):
                a[i] = v
            signal = mv(zip(*H), a)
            for noise in (-0.01, 0.01):
                g = decode([sin(v/17)+noise for v in signal], 1/9)
                assert sum(map(abs, g)) == 4
                h = decode([sin(v/68)+noise for v in mv(H, g)], 0.03)
                assert sum(map(abs, h)) == 4 and all(h[i] == a[i] for i in t)
                assert mv(H, g) == [4*v for v in h]
                assert mv(zip(*H), h) == [4*v for v in g]
            seen[tuple(h)] += 1
    assert len(seen) == 1120 and set(seen.values()) == {4}
    print("signed triples", sum(seen.values()), "routes", len(seen))


def negative_control():
    # Orthogonal signs with no fourth row for this triple.
    R = [row[:8] for row in H[:8]]
    lower = [[row[1], row[0]]+row[2:] for row in R]
    B = [row+row for row in R] + [row+[-x for x in row] for row in lower]
    assert all(mv(B, row) == [16*int(i == j) for j in indices]
               for i, row in enumerate(B))
    a = [int(i in (0, 1, 8)) for i in indices]
    g = decode([sin(x/17) for x in mv(zip(*B), a)], 1/9)
    assert [i for i in indices if g[i]] == [0, 2, 4, 6]
    assert mv(B, g) == [4, 4, 0, 0, 0, 0, 0, 0, 4, 2, 0, -2, 0, -2, 0, -2]
    assert all(abs(mv(B, g)[i]) != 4 for i in indices if not a[i])
    print("orthogonal non-Walsh control: no completion")


def scrambled():
    rows = rng.sample(list(indices), 16)
    cols = rng.sample(list(indices), 16)
    f = [rng.choice([-1, 1]) for _ in indices]
    g = [rng.choice([-1, 1]) for _ in indices]
    return [[H[r][c]*f[i]*g[j] for j, c in enumerate(cols)]
            for i, r in enumerate(rows)]


def build(B):
    # Only this dynamics routine and the test oracle see B.
    A = [[-v for v in row] + row + [int(i == j) for j in indices]
         + [-int(i == j) for j in indices] for i, row in enumerate(B)]
    dy = [rng.uniform(2.75, 3.25) for _ in indices]
    dx = [v/16 for v in mv(zip(*B), dy)]
    q, v = [[rng.uniform(2, 4) for _ in indices] for _ in range(2)]
    w = add(q, dx)+q+add(v, dy)+v
    assert size(mv(A, w)) < 1e-12
    delta = [rng.uniform(-0.1, 0.1) for _ in indices]
    offsets = [asin(d)/2 for d in delta]
    label = [rng.randrange(2) for _ in indices]
    centres = add(offsets, label, pi)
    q, v, p = [[rng.uniform(-pi, pi) for _ in indices] for _ in range(3)]
    source = p+q+add(add(v, centres), mv(B, add(p, q, -1)))+v
    target = [rng.uniform(-pi, pi) for _ in range(64)]
    start = pulse(source, target, 32)

    def residual(x):
        return list(map(wrap, add(mv(A, x), centres, -1)))

    def free(x, t):
        # Exact scalar solution in tan(z-lambda), tangent drift in w.
        e = residual(x)
        assert size(e) < 1.41
        dz = []
        for err, d in zip(e, delta, strict=True):
            c = sqrt(1-d*d)
            r = exp(-2*c*t)
            dz.append(atan(tan(err)*r/(1-d/c*tan(err)*(1-r)))-err)
        return list(map(wrap, add(add(x, w, t), mv(zip(*A), dz), 1/34)))

    return free, start, w, label, residual


def excite(x, base, kick):
    y = x.copy()
    for j, z in enumerate(kick):
        y[base+j] += z/2
        y[base+j+16] -= z/2
    return y


def echo(free, x, base, kick):
    y = free(x, L)
    z = free(excite(y, base, kick), L)
    a, b, c = [diffs(s, 32-base) for s in (x, y, z)]
    obs = [sin(v)+rng.choice([-0.01, 0.01]) for v in add(add(a, b, -2), c)]
    return z, obs


def discover(free, start):
    a = zero.copy()
    for i in rng.sample(list(indices), 3):
        a[i] = 1
    x, obs = echo(free, free(start, L), 32, a)
    g = decode(obs, 1/9)
    x, obs = echo(free, x, 0, [v/4 for v in g])
    h = decode(obs, 0.03)
    p = dot(h, diffs(x, 32))
    q = 4*dot(g, diffs(x, 0))
    switch = cos(p-q)+rng.choice([-0.01, 0.01]) < 0
    for n in range(1, 129):
        delay = n/128
        delta = dot(h, diffs(free(x, delay), 32))-p
        if (1-cos(delta))/2+rng.choice([-0.001, 0.001]) >= 0.994:
            return h, g, switch, delay, x
    raise AssertionError("no delay")


def trials():
    switched = 0
    minimum = T
    for _ in range(128):
        B = scrambled()
        free, start, w, label, residual = build(B)
        h, g, swap, tau, x = discover(free, start)
        assert size(residual(x)) < 1e-8
        assert mv(zip(*B), h) == [4*v for v in g]
        assert sum(map(abs, h)) == sum(map(abs, g)) == 4
        assert swap == bool(dot(h, label) % 2)
        omega = dot(h, diffs(w, 32))
        assert abs(omega*tau-pi) < 0.2
        p = dot(h, diffs(x, 32))
        q = 4*dot(g, diffs(x, 0))
        bright = (1+(-1)**swap*cos(p-q))/2
        work = (T-1024-tau)*bright*(1-cos(omega*tau))/2
        minimum = min(work, minimum)
        assert work > 67584+1024
        switched += swap
    assert 0 < switched < 128
    print(f"128 scrambled trials, {switched} used other port, "
          f"minimum estimated available work {minimum:.3f}")


if __name__ == "__main__":
    masks()
    negative_control()
    trials()
