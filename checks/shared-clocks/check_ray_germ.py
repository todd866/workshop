"""Python 3.10+. Finite and numerical checks for CLOCK_RAY_GERM.md."""
from itertools import combinations
from math import asin, atan, exp, pi, sqrt, tan
from random import Random
from check_ray_copy import A, H, field, mv, plus, pulse, size, wrap

rng = Random(2541)
idx = range(16)
C = [[int(i == j % 16)*(1 if j < 32 else -1) for j in range(64)] for i in idx]
R = A+C


def algebra():
    for i, row in enumerate(R):
        norm = 34 if i < 16 else 4
        assert mv(R, row) == [norm*int(j == i) for j in range(32)]
        assert sum(row) == 0
    h = [int(i in (0, 3, 12, 15)) for i in idx]
    assert mv(H, h) == [4*v for v in h]
    record = mv(zip(*R), h+h)
    assert sum(v != 0 for v in record) == 12
    print("exact Gram matrix and 12-port witness passed")


def null_line(rows):
    # Integer row operations over the rationals. Return None for full
    # column rank or one spanning vector when nullity is exactly one.
    pivot = {}
    for row in rows:
        for j, older in pivot.items():
            if row[j]:
                row = [older[j]*a-row[j]*b for a, b in zip(row, older)]
        if any(row):
            pivot[next(j for j, a in enumerate(row) if a)] = row
    if len(pivot) == 5:
        return None
    assert len(pivot) == 4
    x = [int(i not in pivot) for i in range(5)]
    for j, row in reversed(pivot.items()):
        value = -sum(a*b for a, b in zip(row, x))
        x = [v*row[j] for v in x]
        x[j] = value
    assert any(x) and not any(mv(rows, x))
    return x


def support_check():
    cases = 0
    restricted = 0
    smallest = 64
    for S in combinations(idx, 5):
        cases += 1
        line = null_line([[H[i][j] for i in S] for j in idx if j not in S])
        if line is None:
            continue
        restricted += 1
        h = [0]*16
        for i, a in zip(S, line):
            h[i] = a
        y = mv(zip(*H), h)
        # The optimal auxiliary coefficient either cancels an entry or is 0.
        minimum = sum(min(sum(t != 0 for t in (g-b, g+b, a-g, -a-g))
                          for g in (0, a, -a, b, -b)) for a, b in zip(h, y))
        smallest = min(smallest, minimum)
    assert cases == 4368 and smallest == 12
    print("exact five-index sets", cases, "nontrivial", restricted, "minimum", smallest)


def project(z):
    return mv(zip(*R), [v/(34 if i < 16 else 4) for i, v in enumerate(z)])


def difference(x, y):
    return [a-b for a, b in zip(x, y, strict=True)]


def errors(x, branch):
    return list(map(wrap, difference(mv(R, x), branch)))


def relax(x, branch, time):
    # Integrate each normal angle exactly up to floating-point error.
    raw = field()
    tangent = difference(raw, project(mv(R, raw)))
    assert size(mv(R, tangent)) < 1e-10
    dz = []
    for i, err in enumerate(errors(x, branch)):
        k = 2 if i < 16 else 4
        d = rng.uniform(-0.1, 0.1)
        lam, c = asin(d)/k, sqrt(1-d*d)
        y = tan(k*(err-lam)/2)
        r = exp(-k*c*time)
        new = lam + 2*atan(y*r/(1-d/c*y*(1-r)))/k
        dz.append(new-err)
    return list(map(wrap, plus(plus(x, project(dz)), [time*w for w in tangent])))


def relay():
    # Deliberately exercise all four writes. No claim that this is a
    # sample of the stochastic spending process or of successful funding.
    branch = [rng.randrange(2)*pi for _ in idx]+[rng.randrange(4)*pi/2 for _ in idx]
    x = field()
    x = difference(x, project(errors(x, branch)))
    max_signal = max_setting = 0
    for _ in range(128):
        x = relax(x, branch, 100)
        for i in idx:
            z = mv(A, x)
            j = 16+i
            new = rng.randrange(4)*pi/2
            shift = (new-branch[j])/4
            x = plus(x, [shift*v for v in C[i]])
            branch[j] = new
            assert size(difference(mv(A, x), z)) < 1e-10
        e = errors(x, branch)
        assert size(e[:16]) < 0.052 and size(e[16:]) < 0.03
        x = pulse(x, field(), 32)
        e = errors(x, branch)
        max_signal = max(max_signal, size(e[:16]))
        max_setting = max(max_setting, size(e[16:]))
        assert max_signal < 1.35 and max_setting < 0.2
        for angle, target in zip(mv(C, x), branch[16:]):
            assert round(2*angle/pi) % 4 == round(2*target/pi) % 4
    print(f"128 phase transfers, 2048 setting writes, max errors {max_signal:.6f}, {max_setting:.6f}")


if __name__ == "__main__":
    algebra()
    support_check()
    relay()
