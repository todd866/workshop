"""Payment and two successive transfers, using the RayBraid rotor coordinates."""
from fractions import Fraction as Q
from itertools import product
from math import cos, sin, pi, hypot
from random import Random
from clock_ray_braid import coordinates, transpose

TOL = 1/1024


def board_checks():
    for bits in product(range(2), repeat=6):
        k = sum(a ^ b for a in bits[:3] for b in bits[3:])
        best = min(k, 9-k)
        if best:
            assert best >= 3 and 388-Q(7, 2)*best < 3*128
        else:
            assert 387 > (3+6*Q(1, 1024))*128
    for p in (Q(25, 108), Q(415, 3456), Q(181, 1024)):
        print("Access and limiting offspring", p, 3*p*(2-p))
    assert 1-(1-Q(25, 108)+Q(1, 200))**2 > Q(39, 100)
    assert 3*(1-(1-Q(181, 1024)-Q(1, 200))**2) < 1
    assert Q(61, 100)+Q(39, 100)*Q(17, 20)**3 < Q(17, 20)


def ring(rng, end):
    def balanced(last):
        a = [rng.uniform(-1, 1) for _ in range(3)]
        a.append(a[0]-a[1]+a[2]-last)
        return a+[a[0], a[0]-a[1], a[0]-a[1]+a[2], last]
    q, base = balanced(end), balanced(0.)
    return q, base[:], base


def load(rows):
    return (9-sum(cos(q[-1]) for q, _, _ in rows)**2)/8


def energy(rows):
    e = load(rows)
    for q, v, base in rows:
        e += sum(1-cos(q[4+i]-(q[3+i] if i else 0)-(-1)**i*q[i]) for i in range(4))
        e += sum((a-b)**2 for a, b in zip(v, base))/2
    return e


def relax(rows, h, duration):
    # The last coordinate accumulates outgoing-line energy.
    def rhs(state):
        vel = state[24:48]
        y, w = coordinates(state[:24], 4), coordinates(vel, 4)
        x = sum(cos(v) for v in y[4::5])/3
        f = [sin(v)*(.75*x if j%5 == 4 else 1)+w[j] for j, v in enumerate(y)]
        return vel+[-a for a in transpose(f, 4)]+[sum(a*a for a in w)]

    state = [z for j in (0, 1) for r in rows for z in r[j]]+[0.]
    initial = energy(rows)
    for _ in range(round(duration/h)):
        def step(d, t):
            return [a+t*b for a, b in zip(state, d)]
        a = rhs(state)
        b = rhs(step(a, h/2))
        c = rhs(step(b, h/2))
        d = rhs(step(c, h))
        state = [x+h*(i+2*j+2*k+l)/6 for x, i, j, k, l in zip(state, a, b, c, d)]
    out = [(state[k:k+8], state[24+k:32+k], r[2]) for k, r in zip((0, 8, 16), rows)]
    assert abs(energy(out)+state[-1]-initial) < 2e-6
    return out, state[-1]


def transfer(sign, h):
    rng = Random(42)
    parent = [ring(rng, (0 if sign == 1 else pi)+.001*(j+1)) for j in range(3)]
    for generation in range(2):
        assert energy(parent) < TOL
        before = energy(parent)
        discarded = load(parent)
        crosses = [[r, ring(rng, pi/2), ring(rng, pi/2)] for r in parent]
        paid = sum(map(load, crosses))
        assert 3-1e-12 <= paid <= 3+1.5*TOL
        early = [relax(c, h, 16) for c in crosses]
        if generation == 0:
            print("Largest energy after 16", max(energy(c) for c, _ in early))
        first = []
        for c, e in early:
            final, more = relax(c, h, 16)
            first.append((final, e+more))
        assert all(energy(c) < TOL for c, _ in first)
        discarded += sum(load(c) for c, _ in first)
        groups = list(zip(*(c for c, _ in first)))
        paid += sum(map(load, groups))
        assert paid <= 3+6*TOL and 128*paid < 387
        assert all(energy(g) < 1 for g in groups)
        second = [relax(g, h, 32) for g in groups]
        emitted = sum(x for _, x in first+second)
        error = abs(before+paid-discarded-emitted-sum(energy(g) for g, _ in second))
        assert error < 5e-6
        worst = 0.
        for g, _ in second:
            assert energy(g) < TOL
            for q, v, base in g:
                phase = q[0]-q[1]+q[2]-q[3]
                worst = max(worst, hypot(cos(phase)-sign, sin(phase)))
        print(sign, h, generation+1, "mounts", paid, "balance error", error, "phase error", worst)
        assert worst < .001
        # Use only recipients as the next donor. No resetting of their states.
        parent = second[1][0]


if __name__ == "__main__":
    board_checks()
    for s, step in product((1, -1), (.04, .02)):
        transfer(s, step)
