"""RayIntake. Conditional mechanical tests, Python 3.10+, no external packages."""
from math import sin, cos, pi, sqrt
from random import Random
from clock_ray_braid import coordinates, transpose
from check_ray_remount import load, energy, relax, TOL

K = 1/8192
Z = sqrt(K)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def project(v):
    # Three independent rates of one ring, in the kernel of the five outputs.
    basis = []
    for a, b, c in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
        z = [a, b, c, a-b+c, a, a-b, a-b+c, 0]
        for e in basis:
            coeff = dot(z, e)
            z = [x-coeff*y for x, y in zip(z, e)]
        basis.append([x/sqrt(dot(z, z)) for x in z])
    return [sum(dot(v, e)*e[i] for e in basis) for i in range(8)]


def random_ring(rng):
    q = [rng.random()*2*pi for _ in range(8)]
    v = [Z*rng.uniform(-1, 1) for _ in range(8)]
    return q, v, project(v)


def weak(rows, paired, h):
    # In scaled time sqrt(K)*t the pilot has unit stiffness and unit damping.
    # Pad a pair by an inert row for the three-row coordinate code.
    n = len(rows)
    padded = list(rows)+[([0.]*8, [0.]*8, [0.]*8)]*(3-n)
    q = [x for r in padded for x in r[0]]
    v = [x/Z for r in padded for x in r[1]]

    def potential(z):
        y = coordinates(z, 4)
        return sum(1-cos(x) for i, x in enumerate(y) if i%5 != 4) + (
            1+cos(y[4]-y[9]) if paired else 0)

    def rhs(state):
        speed = state[24:48]
        y, w = coordinates(state[:24], 4), coordinates(speed, 4)
        f = [b+(sin(a) if i%5 != 4 else 0.) for i, (a, b) in enumerate(zip(y, w))]
        if paired:
            t = sin(y[4]-y[9])
            f[4] -= t
            f[9] += t
        return speed+[-a for a in transpose(f, 4)]+[dot(w, w)]

    state = q+v+[0.]
    for _ in range(round(64/h)):
        def step(d, t):
            return [a+t*b for a, b in zip(state, d)]
        a = rhs(state)
        b = rhs(step(a, h/2))
        c = rhs(step(b, h/2))
        d = rhs(step(c, h))
        state = [x+h*(i+2*j+2*k+l)/6 for x, i, j, k, l in zip(state, a, b, c, d)]
    w = state[24:48]
    err = K*abs(potential(q)+dot(v, v)/2-potential(state[:24])-dot(w, w)/2-state[-1])
    assert err < 1e-7
    out = [(state[i:i+8], [Z*x for x in w[i:i+8]], r[2])
           for i, r in zip(range(0, 8*n, 8), rows)]
    for _, v1, base in out:
        assert max(abs(x-y) for x, y in zip(project(v1), base)) < 1e-11
    assert potential(state[:24]) < 1e-7
    assert max(map(abs, coordinates(w, 4))) < 1e-4
    return out, K*potential(q), err


def check(seed, h):
    rng = Random(seed)
    founders, startup, err = weak([random_ring(rng) for _ in range(3)], False, h)
    s = sum(cos(r[0][-1]) for r in founders)
    assert 128*(startup+energy(founders)) < 146
    if abs(s) < 1.5:
        return False
    sign = 1 if s > 0 else -1
    donor, _ = relax(founders, h, 48)
    assert energy(donor) < TOL
    for cycle in range(2):
        pairs = [weak([random_ring(rng), random_ring(rng)], True, h) for _ in range(3)]
        err = max([err]+[x[2] for x in pairs])
        for pair, _, _ in pairs:
            assert abs(sum(cos(x[0][-1]) for x in pair)) < TOL
            if abs(sin(pair[0][0][-1])) < sin(pi/200):
                print("Transfer lost at dead centre", seed, cycle)
                return False
        groups = [[r]+pair for r, (pair, _, _) in zip(donor, pairs)]
        local = sum(energy(pair)-load(pair) for pair, _, _ in pairs)
        assert local < TOL
        paid = sum(x[1] for x in pairs)+local+sum(map(load, groups))
        crossed = [relax(g, h, 48)[0] for g in groups]
        assert all(energy(g) < TOL for g in crossed)
        new = list(zip(*crossed))
        paid += sum(map(load, new))
        assert 377.5 < 128*paid <= 386
        mature = [relax(g, h, 32)[0] for g in new]
        for g in mature:
            assert energy(g) < TOL
            assert all(sign*cos(q[0]-q[1]+q[2]-q[3]) > .99999 for q, _, _ in g)
        donor = mature[1]
        print(seed, h, sign, cycle+1, "cost upper", 128*paid, "pilot error", err, flush=True)
    return sign


if __name__ == "__main__":
    for dt in (.04, .02):
        seen = set()
        for i in range(40):
            result = check(i, dt)
            if result:
                seen.add(result)
            if len(seen) == 2:
                break
        assert seen == {-1, 1}
