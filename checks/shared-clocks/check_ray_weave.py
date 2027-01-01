"""Exact geometry and numerical stress tests for CLOCK_RAY_WEAVE.md."""
from itertools import combinations, product
from math import comb, cos, pi, prod, sin

D, N = 8, 16


def diff(xs, d):
    for _ in range(d):
        xs = [b-a for a, b in zip(xs, xs[1:])]
    return xs


def assemble(free, word):
    xs = list(word)
    for seed in reversed(free):
        row = [seed]
        for y in xs:
            row.append(row[-1]+y)
        xs = row
    return xs


def determinant(rows):
    # Bareiss elimination. All leading minors used here are nonzero.
    a = [row[:] for row in rows]
    prev = 1
    for k in range(len(a)-1):
        pivot = a[k][k]
        assert pivot
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                a[i][j], rem = divmod(a[i][j]*pivot-a[i][k]*a[k][j], prev)
                assert not rem
        prev = pivot
    return a[-1][-1]


def exact():
    # Quarter-turn units for signs, eighth-difference gears on integer lifts.
    st = [(-1)**(D-j)*comb(D, j) for j in range(D+1)]
    assert sum(map(abs, st)) == 256 and sum(x*x for x in st) == 12870
    for j in range(D):
        assert diff([i**j for i in range(N)], D) == [0]*(N-D)
    count = 0
    for indices in combinations(range(N), D):
        det = determinant([[i**j for j in range(D)] for i in indices])
        assert det == prod(j-i for i, j in combinations(indices, 2)) > 0
        count += 1
    assert count == 12870
    alt = [(-1)**i for i in range(N)]
    assert diff(alt, D) == [256*x for x in alt[:N-D]]
    assert diff([1]*N, D) == [0]*(N-D)
    seen = set()
    for word in product((-1, 1), repeat=N-D):
        for k in range(3):
            phases = assemble([k*(i+1) for i in range(D)], word)
            assert len(phases) == N
            assert tuple(diff(phases, D)) == word
            assert [a % 4 for a in diff([x % 4 for x in phases], D)] == [s % 4 for s in word]
            # A quarter turn at one gear takes it to a neutral boundary.
            assert all((s+z//256) % 2 == 0 for s, z in zip(word, diff(alt, D)))
        seen.add(tuple(x % 4 for x in phases))
    assert len(seen) == 256
    print(count, "nonzero minors,", len(seen), "patterns, worst-case degrees", 90/2**D)


def rhs(y, link):
    a, u, b, v = y
    return (u, cos(a)*(sin(a)+link*sin(b))/4-2*u,
            v, cos(b)*(sin(b)+link*sin(a))/4-2*v)


def evolve(y, link, duration, steps):
    def add(x, slope, h):
        return tuple(t+h*v for t, v in zip(x, slope))
    h = 1/steps
    for _ in range(duration*steps):
        p = rhs(y, link)
        q = rhs(add(y, p, h/2), link)
        r = rhs(add(y, q, h/2), link)
        s = rhs(add(y, r, h), link)
        y = add(y, [a+2*b+2*c+d for a,b,c,d in zip(p,q,r,s)], h/6)
    return y


def relay(sign, steps):
    donor = (sign*pi/4, 0.)
    history = []
    for _ in range(2):
        y = evolve((*donor, 0., 0.), 1, 20, steps)
        history.extend(y)
        for a, v in (y[:2], y[2:]):
            assert pi/4 <= sign*a <= pi/2 and 0 <= sign*v <= 1/4
            assert v*v/2 + cos(a)**2/8 < 3/32
        donor = y[2:]
    # After disconnection, perturb both relations toward the neutral point.
    a,u,b,v = y
    z = evolve((a-sign*0.15,u,b-sign*0.15,v), 0, 150, steps)
    assert max(abs(z[j]-sign*pi/2) for j in (0,2)) < 1e-8
    assert evolve((0.,)*4, 1, 20, steps) == (0.,)*4
    return history + list(z)


if __name__ == "__main__":
    assert __debug__, "Enable assertions"
    exact()
    for s in (-1, 1):
        x, y = relay(s, 50), relay(s, 100)
        err = max(abs(a-b) for a,b in zip(x,y))
        assert err < 1e-8
        print("sign", s, "recipient angles after each contact", y[2], y[6],
              "max step-halving difference", err)
