"""Independent finite checks. Run with Python 3, standard library only."""
import itertools
import math
from fractions import Fraction as F
from random import Random
from statistics import mean

# Use collective coordinates scaled by sqrt(m) to avoid irrational arithmetic.
# E_ji = X_j-X_(j-1) - Qhat_(j-1)-Phat_(j-1) + sqrt(m_j) Q_ji.
# Represent sqrt(m_j) Q_ji and sqrt(m_j) P_ji as canonical axes with
# bracket m_j. L,H are the field preparation axes.
def add(a, b, scale=1):
    c = dict(a)
    for k, x in b.items():
        c[k] = c.get(k, 0) + scale*x
    return {k: v for k, v in c.items() if v}


def axes(widths):
    x = []
    t = {}
    for j in range(2*len(widths)):
        t = add(t, {("L", j): 1})
        if j:
            t = add(t, {("H", j-1): 1})
        if j % 2:
            x.append(t)
    e = []
    for j, m in enumerate(widths):
        z = x[j]
        if j:
            z = add(z, x[j-1], -1)
            old = widths[j-1]
            z = add(z, {(a, j-1, i): -F(1, old)
                        for i in range(old) for a in ("Q", "P")})
        e.extend(add(z, {("Q", j, i): 1}) for i in range(m))
    return e


def bracket(a, b, widths):
    dual = {"L": "H", "H": "L", "Q": "P", "P": "Q"}
    value = F(0)
    for key, val in a.items():
        t = key[0]
        weight = widths[key[1]] if t in ("Q", "P") else 1
        value += (1 if t in ("L", "Q") else -1)*weight*val*b.get((dual[t],)+key[1:], 0)
    return value


def check():
    count = 0
    for births in itertools.product((0, 1), repeat=5):
        widths = list(itertools.accumulate(births, initial=1))
        rows = axes(widths)
        for a, b in itertools.combinations(rows, 2):
            assert bracket(a, b, widths) == 0
            count += 1
    broken = axes([1, 1])
    broken[1].pop(("P", 0, 0))
    assert bracket(*broken, [1, 1]) == 1
    print(f"32 histories, {count} exact record bracket checks, missing backaction detected")
    for m in range(1, 129):
        r = F(1, 2)**m
        for p in (r, F(3, 4)**m):
            assert 5*r*r+10*((1-p)*r+p*r/2) <= 10*r
            assert (1+p/3)*F(4, 3)**m <= F(4, 3)**m+F(1, 3)
    print("256 exact growth and error budget checks")


def clip(x):
    if abs(x) >= 1:
        return math.copysign(1, x)
    return (3*x-x**3)/2


def run(seed, adaptive, n, mirror):
    rnd = Random(seed)
    u = mirror*rnd.gauss(0, math.sqrt(1.5))
    m, phase, last, peak = 1, 0, 0, 0
    counts = []
    for j in range(n):
        r = math.sqrt(m)
        q = [mirror*rnd.gauss(0, math.sqrt(.5)) for _ in range(m)]
        p = [mirror*rnd.gauss(0, math.sqrt(.5)) for _ in range(m)]
        y = [u/r+x for x in q]
        s = [clip(x) for x in y]
        flags = [rnd.random() < .5+.25*x*x for x in s]
        h = mirror*rnd.gauss(0, math.sqrt(2))
        new = u+h-sum(p)/r+sum(-a-20*b for a, b in zip(y, s))/r
        reduced = -20*sum(s)/r+h-(sum(p)+sum(q))/r
        assert math.isclose(new, reduced, abs_tol=1e-10)
        b = math.copysign(1, sum(y))*(-1)**j
        if phase and phase != b:
            last = j
        phase = b
        peak = max(peak, abs(u)/r)
        counts.append(m)
        m += int(adaptive and all(flags))
        u = new
    return m, phase, last, peak, sum(counts)


if __name__ == "__main__":
    check()
    n = 512
    for adaptive in (False, True):
        rows = [run(7230+t, adaptive, n, 1) for t in range(128)]
        for t, (m, b, j, peak, count) in enumerate(rows):
            assert run(7230+t, adaptive, n, -1) == (m, -b, j, peak, count)
        print(f"adaptive={adaptive}, 128 antithetic pairs, {n} rows, seeds 7230..7357")
        print(f"mean final width {mean(r[0] for r in rows):.3f}, "
              f"mean active pointers {mean(r[4] for r in rows):.1f}, "
              f"latest phase change {max(r[2] for r in rows)}")
    print(f"width bounds at {n}: {math.log2(1+n/2):.4f} to {math.log(4/3+n/3, 4/3):.4f}")
