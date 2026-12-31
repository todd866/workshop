"""Exact controls for FirstReturnTrace. Uses only Python's standard library."""

from fractions import Fraction
from itertools import combinations, product
from math import gcd


def distance(x):
    return abs(x - round(x))


def rational_grid():
    trials = useful = 0
    for m in range(5, 33):
        for a, b in product(range(m), repeat=2):
            for cap in (1, 2, 3):
                if 2 * cap >= m:
                    continue
                prev = m
                for q in range(1, m + 1):
                    miss = max(min(i * q % m, -i * q % m) for i in (a, b))
                    if miss <= cap:
                        break
                    prev = min(prev, miss)
                p, r = ((q * i + m // 2) // m for i in (a, b))
                assert gcd(p, r, q) == 1
                # G may approach prev/m from below. Strictness matters at ties.
                # For q = 1 there are no earlier rejections and s is capped at 1.
                s = min(q, (q * (2 * prev - miss) + 2 * m - 1) // (2 * m))
                assert s >= 1
                assert len({(i * p + j * r) % q
                            for i, j in product(range(s), repeat=2)}) == s * s
                trials += 1
                useful += int(s > 1)
    assert (trials, useful) == (34169, 25444)
    print(f"Rational stops {trials}, of which {useful} certify at least two symbols")


def sharp_examples():
    for q in (11, 51, 101, 1001):
        radius = Fraction(2 * q - 1, q * (q + 1))
        x, y = (2 + radius) / q, (2 - radius) / q
        prev = min(max(distance(i * x), distance(i * y)) for i in range(1, q))
        assert prev > radius and max(distance(q * x), distance(q * y)) == radius
        assert round(q * x) == round(q * y) == 2 and q * radius < 2
        print(f"Sharp family q={q}, q times radius = {q * radius}")


def noisy_example():
    eta = Fraction(1, 10000)
    x, y = (48 + eta) / 46, (51 - eta) / 46
    tau = Fraction(1, 10) + eta
    misses = []
    for n in range(1, 47):
        # Opposite bounded errors on lifted turns, switching sign on each wrap.
        error = (-1) ** n * eta
        X, Y = n * x + error, n * y - error
        miss = max(distance(X), distance(Y))
        if miss <= tau:
            break
        misses.append(miss)
    q, a, b = n, round(X), round(Y)
    assert (q, a, b) == (46, 48, 51)
    G, E = tau - eta, miss + eta
    assert min(misses) > tau and E == 3 * eta
    assert max(abs(q * x - a), abs(q * y - b)) <= E <= 2 * G
    D = 12
    s = min(q, D, 1 + int(q * (G - E / 2)))
    assert s == 5
    print(f"Observed q={q}, G={G}, E={E}, marks={D * q}, certified side={s}")
    return q, a, b, D, s


def matrix_check(q, a, b, D, s):
    period = D * q

    def survives(i, j, v, w, k, u):
        # A complete character average equals this integer divisibility test.
        return (q * (i - u) + a * (v - j) + b * (k - w)) % period == 0

    for side in (s, s + 1):
        false = true = 0
        for i, j, v, w, k, u in product(range(side), repeat=6):
            legal = i == u and j == v and w == k
            hit = survives(i, j, v, w, k, u)
            assert not legal or hit
            true += int(legal)
            false += int(hit and not legal)
        assert true == side**3 and (false == 0) == (side == s)
        print(f"Side {side}, {side**6} products, {true} correct, {false} false survive")

    # All pairs distinguish their digit columns even at the failing width.
    for p, r in combinations((q, a, b), 2):
        pairs = {(p * i + r * j) % period for i, j in product(range(s + 1), repeat=2)}
        assert len(pairs) == (s + 1)**2
    assert survives(4, 5, 0, 2, 4, 1) and 3 * q - 5 * a + 2 * b == 0
    print("All pairs pass at side six. The joint residual 3q - 5a + 2b vanishes.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    rational_grid()
    sharp_examples()
    matrix_check(*noisy_example())
