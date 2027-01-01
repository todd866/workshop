"""Exact fitting, holdout, withdrawal and failure controls."""
from fractions import Fraction as F
from itertools import product


def fit(x, y, z, w):
    return (y*(x+z)+z*(y+w))/(y*y+z*z)


def energy(q, x, y):
    return x*x+y*y-q*x*y


count = 0
for i, x, y in product(range(-7, 8), range(-3, 4), range(-3, 4)):
    if x == y == 0:
        continue
    q = F(i, 4)
    z = q*y-x
    w = q*z-y
    r = fit(x, y, z, w)
    assert r == q
    a, b = z, w
    for _ in range(16):
        z, w = w, q*w-z
        a, b = b, r*b-a
        assert b == w
    for gain in (F(0), F(1, 2), F(9, 10), F(1)):
        u, v = a, b
        for _ in range(12):
            u, v = gain*v, gain*(r*v-u)
        assert energy(r, u, v) == gain**24*energy(q, a, b)
    count += 1
assert count == 720
# Superpose q=0 and q=1 modes, each starting at (1, 0).
r = fit(F(2), F(0), F(-2), F(-1))
assert r == F(1, 2) and r*(-1)+2 != 1
print(count, "single-mode traces passed. Two-mode holdout failed as expected.")
