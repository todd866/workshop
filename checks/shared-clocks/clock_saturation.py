"""Finite checks for CLOCK_SATURATION.md. Standard library only."""
from fractions import Fraction as F
from math import erfc, exp, log, pi, sqrt
from random import Random


def basis(name, j):
    return {(name, j): 1}


def add(*args):
    out = {}
    for sign, a in args:
        for key, val in a.items():
            out[key] = out.get(key, 0) + sign * val
    return {k: v for k, v in out.items() if v}


def omega(a, b):
    dual = {"L": "H", "H": "L", "Q": "P", "P": "Q"}
    return sum((1 if key in ("L", "Q") else -1) * val * b.get((dual[key], j), 0)
               for (key, j), val in a.items())


def cov(a, b):
    return F(sum(v * b.get(k, 0) for k, v in a.items()), 2)


def check(n):
    t = []
    prev = {}
    for i in range(2*n+2):
        prev = add((1, prev), (1, basis("L", i)),
                   (1, basis("H", i-1) if i else {}))
        t.append(prev)
    for i, u in enumerate(t):
        for j, v in enumerate(t):
            assert omega(u, v) == (j > i) - (j < i)
            assert omega(u, basis("H", j)) == int(j <= i)
    obs = [add((1, t[1]), (1, basis("Q", 0)))]
    for j in range(n):
        x, b, nxt = t[2*j+1:2*j+4]
        db = add((1, b), (-1, x))
        assert cov(db, db) == 1
        obs.append(add((1, nxt), (-1, x), (1, basis("Q", j+1)),
                       (-1, basis("Q", j)), (-1, basis("P", j))))
    for i, a in enumerate(obs):
        for j, b in enumerate(obs):
            assert not omega(a, b)
            wanted = (2 if i == 0 else F(7, 2)) if i == j else -F(abs(i-j) == 1, 2)
            assert cov(a, b) == wanted
    print(f"{len(t)} field windows, {len(obs)**2} commuting and covariance checks passed")


def amplitude(i):
    return sqrt(28*log(200*(i+1)*(i+2)))


def sat(t):
    if abs(t) >= 1:
        return 1 if t > 0 else -1
    return (15*t-10*t**3+3*t**5)/8  # bounded, C2 at both ends


def simulate(n, runs):
    rng = Random(7143)
    std = sqrt(0.5)
    a = [amplitude(i) for i in range(n+1)]
    all_ok = [0]*3
    final_ok = [0]*3
    for r in range(runs):
        sign = 1 if r % 2 else -1
        x = rng.gauss(0, sqrt(1.5))
        q = rng.gauss(0, std)
        y0 = sign*a[0]+x+q
        ys = [y0]*3
        ok = [sign*y0 > 0]*3
        d = [sign*a[0]]*3
        for i in range(n):
            xn = x+rng.gauss(0, sqrt(2))
            qn, p = rng.gauss(0, std), rng.gauss(0, std)
            sign *= -1
            for k in range(3):
                y = ys[k]
                if k == 2:
                    target = -6*sat(2*y/(a[0] if i == 0 else 6))
                else:
                    target = -a[k*(i+1)]*sat(2*y/a[k*i])
                d[k] += target-y-p
                ys[k] = d[k]+xn+qn
                assert abs(ys[k]-(target+xn-x+qn-q-p)) < 1e-10
                ok[k] &= sign*ys[k] > 0
            x, q = xn, qn
        for k in range(3):
            all_ok[k] += int(ok[k])
            final_ok[k] += int(sign*ys[k] > 0)
    print(f"seed 7143, {runs} paths of {n} handoffs, identical input draws")
    for k, rule in enumerate(("fixed at initial", "growing", "fixed at 6 after seed")):
        print(f"{rule}: all correct {all_ok[k]}, last correct {final_ok[k]}")


if __name__ == "__main__":
    check(64)
    for k in range(401):
        gap = k/10
        assert erfc(gap/2) >= 2/sqrt(pi)*exp(-2-gap**2/2)
    print("401 Gaussian overlap checks passed")
    print("step   target   squared target   cumulative union bound")
    for j in (0, 1, 10, 1000, 10**6):
        a = amplitude(j)
        print(f"{j:7} {a:8.4f} {a*a:12.4f} {0.01*(1-1/(j+2)):.10f}")
    simulate(1000, 1000)
