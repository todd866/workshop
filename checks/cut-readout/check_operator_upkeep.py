"""Exact selection, inheritance and accessible-volume checks. Standard library."""
from fractions import Fraction as Q
from itertools import product
from math import factorial, comb


def rate(k, c):
    return max(0, k*(k+1-c))*Q(factorial(k), k**k)


def move(x, i, d):
    u, v, z = x
    return ((u+1) % 3, (3*v+i) % 10,
            tuple(t+(i == j) for j, t in enumerate(z[:d])))


def test_routes():
    n = 0
    for d, k, u, v in product(range(4), (2, 3), range(3), range(10)):
        x = u, v, (0,)*d
        fresh = {x}
        for i in range(k):
            y = move(x, i, d)
            fresh.add(y)
            for j in range(k):
                fresh.add(move(y, j, d))
        assert len(fresh) == 1+k+k*k
        n += 1
    print(n, "full harvests")
    for d in range(4):
        ball = {(0, 0, (0,)*d)}
        row = []
        for r in range(1, 25):
            ball |= {move(x, i, d) for i in range(3) for x in ball}
            assert comb(r+d, d) <= len(ball) <= 30*comb(r+d, d)
            if r in (2, 6, 12, 24):
                row.append(len(ball))
        print("tag axes", d, "ball sizes", row)


def test_selection():
    for k in range(1, 8):
        kept = sum(len(set(ids)) == k for ids in product(range(k), repeat=k))
        assert kept == factorial(k)
    for j in range(191):
        c = Q(j, 70)
        vals = {k: rate(k, c) for k in range(1, 65)}
        best = {k for k in vals if vals[k] == max(vals.values())}
        expected = {2} if j < 70 else {2, 3} if j == 70 else {3} if j < 190 else {3, 4}
        assert best == expected
    assert rate(3, Q(2)) == Q(4, 3)
    assert rate(4, Q(2)) == Q(9, 8)
    assert rate(2, Q(2)) == 1
    print("191 prices x 64 sizes, exact inheritance for 1 through 7")


if __name__ == "__main__":
    test_routes()
    test_selection()
