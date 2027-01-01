"""A finite relay with no original seed in the second contact. Python 3.10+."""
from math import cos, sin, pi, hypot
from random import Random
from clock_ray_braid import coordinates, transpose


def row(n, target, rng):
    def lift(angle):
        q = [rng.uniform(-2, 2) for _ in range(n-1)]
        q.append(sum((-1)**j*x for j, x in enumerate(q))-angle)
        path = []
        for j, x in enumerate(q):
            path.append((path[-1] if path else 0.)+(-1)**j*x)
        return q+path
    return lift(target), lift(0.)


def run(n, sign, h):
    rng = Random(91+n)
    first = 0. if sign == 1 else pi
    rows = [row(n, x, rng) for x in (first, pi/2, pi/2, pi/2)]
    base = [r[1][:] for r in rows]
    assert len({round(v, 9) for b in base for v in b[:n]}) == 4*n
    m = 6*n

    def evolve(ids, shared, duration):
        q, v = [sum((rows[i][k] for i in ids), []) for k in range(2)]
        free = sum((base[i] for i in ids), [])
        assert max(map(abs, coordinates(free, n))) < 1e-12
        y = q+v+[0.]

        def state(y):
            a = coordinates(y[:m], n)
            c = [cos(x) for x in a[n::n+1]]
            spring = sum(1-cos(x) for j, x in enumerate(a) if j % (n+1) != n)
            kinetic = sum((v-w)**2 for v, w in zip(y[m:2*m], free))/2
            load = (9-sum(c)**2)/8 if shared else 3*sum(1-x*x for x in c)/8
            return kinetic+spring+load, c

        def rhs(y):
            v = y[m:2*m]
            a, b = coordinates(y[:m], n), coordinates(v, n)
            mean = sum(cos(x) for x in a[n::n+1])/3
            f = []
            for j, (x, w) in enumerate(zip(a, b)):
                scale = .75*(mean if shared else cos(x)) if j % (n+1) == n else 1.
                f.append(scale*sin(x)+w)
            return v+[-x for x in transpose(f, n)]+[sum(w*w for w in b)]

        initial = state(y)[0]
        for _ in range(round(duration/h)):
            def stage(k, step):
                return rhs([x+step*t for x, t in zip(y, k)])
            a = rhs(y)
            b = stage(a, h/2)
            c = stage(b, h/2)
            d = stage(c, h)
            y = [x+h*(i+2*j+2*k+l)/6 for x, i, j, k, l in zip(y, a, b, c, d)]
        end, tips = state(y)
        assert abs(end+y[-1]-initial) < 2e-6
        for j, i in enumerate(ids):
            off = 2*n*j
            rows[i] = y[off:off+2*n], y[m+off:m+off+2*n]
        return initial, end, tips

    initial, cut, tips = evolve([0, 1, 2], True, 12)
    assert abs(initial-1) < 1e-12 and cut < 3/8 and min(sign*x for x in tips) > 0
    released, _, _ = evolve([0, 1, 2], False, 4)
    assert released <= cut+1e-12
    # Perturb one recipient through an output velocity, orthogonal to free motion.
    rows[1][1][-1] += .4
    damaged, healed, _ = evolve([0, 1, 2], False, 24)
    assert .04 < damaged < 3/8 and healed < 1e-4
    # Original row zero is now absent. Only the two recipients meet row three.
    joined, second, _ = evolve([1, 2, 3], True, 16)
    assert joined < 1 and second < 3/8
    split, residual, _ = evolve([1, 2, 3], False, 48)
    assert split <= second+1e-12 and residual < 1e-8
    err = 0.
    for i in (1, 2, 3):
        q, v = rows[i]
        angle = sum((-1)**j*x for j, x in enumerate(q[:n]))
        err = max(err, hypot(cos(angle)-sign, sin(angle)))
        assert max(abs(x-y) for x, y in zip(v, base[i])) < 1e-4
    assert err < 1e-4
    return cut, damaged, healed, joined, err


if __name__ == "__main__":
    for n in (4, 8, 16):
        for sign in (1, -1):
            coarse, fine = (run(n, sign, h) for h in (.04, .02))
            assert max(abs(x-y) for x, y in zip(coarse, fine)) < 1e-5
            print(n, sign, "cut, damaged, healed, joined, error", *fine, flush=True)
