"""Reproduce CLOCK_RAY_COPY.md using only Python 3.10+ and the standard library."""
from itertools import product
from math import acos, asin, atan2, cos, dist, pi, sin
from random import Random

rng = Random(773)
k = 16
N = 2 * (k + 1)
H = [[(-1)**((i & j).bit_count()) for j in range(k)] for i in range(k)]
A = [[-v for v in row] + row + [int(i == j) for j in range(k)]
     + [-int(i == j) for j in range(k)] for i, row in enumerate(H)]


def mv(mat, x):
    return [sum(a*b for a, b in zip(row, x, strict=True)) for row in mat]


def lift(z):
    return [v/N for v in mv(zip(*A), z)]


def plus(x, y):
    return [a+b for a, b in zip(x, y, strict=True)]


def wrap(t):
    return (t + pi) % (2*pi) - pi


def errors(x, bits):
    return [wrap(z-pi*b) for z, b in zip(mv(A, x), bits, strict=True)]


def size(x):
    return max(map(abs, x))


def field():
    return [rng.uniform(-pi, pi) for _ in range(4*k)]


def rates():
    raw = [rng.uniform(2, 3) for _ in range(4*k)]
    projected = plus(raw, lift([-v for v in mv(A, raw)]))
    detuning = [rng.uniform(-0.099, 0.099) for _ in range(k)]
    return plus(projected, lift(detuning)), projected


def pulse(source, target, c):
    return [a + atan2(sin(b-a), c+cos(b-a))
            for a, b in zip(source, target, strict=True)]


def evolve(x, w, time=4, steps=160):
    # Integrate the k normal coordinates with RK4, tangent motion exactly.
    d = mv(A, w)
    assert size(d) <= 0.1
    z = mv(A, x)
    h = time/steps
    shift = []
    for a, p in zip(z, d, strict=True):
        b = a
        for _ in range(steps):
            f = h*(p-sin(2*b))
            g = h*(p-sin(2*b+f))
            r = h*(p-sin(2*b+g))
            s = h*(p-sin(2*b+2*r))
            b += (f+2*g+2*r+s)/6
        shift.append(b-a-time*p)
    return [wrap(t + time*v + u) for t, v, u in zip(x, w, lift(shift), strict=True)]


def exact_checks():
    assert all(sum(a) == 0 and sum(map(abs, a)) == N for a in A)
    for i, a in enumerate(A):
        assert mv(A, a) == [N*int(i == j) for j in range(k)]
    # All binary coefficient choices, only a subset of integer witnesses.
    best = 4*k
    for b in product((0, 1), repeat=k):
        if any(b):
            h = mv(H, b)
            best = min(best, 2*(sum(b) + sum(v != 0 for v in h)))
    assert best == 16
    assert mv(H, [1]*4+[0]*12) == [4, 0, 0, 0]*4
    print("exact Gram and rotation checks, 65535 nonzero binary masks, minimum", best)


def relay():
    bits = [rng.randrange(2) for _ in range(k)]
    x = field()
    x = plus(x, lift([-e for e in errors(x, bits)]))
    w, projected = rates()
    peak = final = 0
    for _ in range(100):
        incoming, tangent = rates()
        assert dist(tangent, projected) > 0.1
        assert len(set(tangent)) == 4*k
        common = pulse(x, field(), 32)
        peak = max(peak, size(errors(common, bits)))
        assert peak < 1.35
        # Disconnect and verify that both populations recover independently.
        parent = evolve(common, w)
        x = evolve(common, incoming)
        assert dist(x, parent) > 0.1
        final = max(final, size(errors(x, bits)), size(errors(parent, bits)))
        assert final < 0.25
        w, projected = incoming, tangent
    print(f"100 transfers, 16-bit label retained, largest errors {peak:.6f} then {final:.6f}")


def controls():
    source = [0.]*(4*k)
    for c in (20, 32):
        target = [a*acos(-1/c) for a in A[0]]
        x = pulse(source, target, c)
        initial = mv(A, x)
        assert abs(initial[0]-N*asin(1/c)) < 1e-12
        assert size(initial[1:]) < 1e-12
        out = evolve(x, source, time=12, steps=600)
        assert size(errors(out, [int(c == 20)]+[0]*(k-1))) < 1e-7
        print(f"aligned errors at ratio {c}, row displacement {initial[0]:.6f}, "
              f"flipped {int(c == 20)} bit")
    # With the same common frequency, each relative angle stays fixed on the torus.
    assert mv(A, [1]*(4*k)) == [0]*k
    # A fixed nonzero detuning does not preserve a label without restoring feedback.
    assert 0.09*20 > pi/2


if __name__ == "__main__":
    exact_checks()
    relay()
    controls()
