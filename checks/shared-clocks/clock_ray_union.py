"""Exact checks for the rotor admissions in CLOCK_RAY_UNION.md. No dependencies."""
from fractions import Fraction as Q
from functools import cache
from itertools import product

SIGNS = (-1, 1)


def available(k, s, fee):
    return k * (1 - fee) > Q(s*s, 2*(2*k+1))


def tight(fee):
    assert 0 < fee < 1
    k = 1
    while not available(k, 2, fee):
        k += 1
    return k-1


def kinetic(m, s, u):
    return m * (u+Q(s, m))**2 / 2


def dock(m, s, a, u):
    # Direct lab-frame balance, checked separately against relative motion.
    before = kinetic(m, s, u) + kinetic(1, a, u)
    change = before - kinetic(m+1, s+a, u)
    assert change == Q(m, 2*(m+1)) * (a-Q(s, m))**2 > 0
    return change


def optimal(horizon, fee, current):
    # Counts equiprobable input words on which the NEXT pair is funded.
    # A fresh decision is allowed after every prefix, including every failure
    # of prediction that leaves enough cash to proceed.
    @cache
    def count(k, s):
        if k and not available(k, s, fee):
            return 0
        if k == horizon:
            return 1
        if current:
            return sum(max(count(k+1, s+a+b) for b in SIGNS) for a in SIGNS)
        return max(sum(count(k+1, s+a+b) for a in SIGNS) for b in SIGNS)
    return Q(count(0, 0), 2**horizon)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    u = Q(7, 3)
    cases = 0
    for k in range(1, 51):
        m = 2*k-1
        for s in range(1-m, m, 2):
            for a, b in product(SIGNS, repeat=2):
                released = dock(m, s, a, u) + dock(m+1, s+a, b, u)
                assert released == 1 + Q(s*s, 2*m) - Q((s+a+b)**2, 2*(m+2))
                if s == 0:
                    assert released == (1 if a != b else Q(m, m+2))
                    assert dock(m, s, a, u) == dock(m, s, -a, u)
                cases += 1
    print("two-admission balances", cases)

    for s, a in product((-2, 0, 2), SIGNS):
        b = -1 if s > 0 else 1
        assert s+a+b in (-2, 0, 2)

    # Exact threshold ties cannot pay the next fee at finite times.
    for j in range(1, 51):
        fee = 1-Q(2, j*(2*j+1))
        assert tight(fee) == j
        assert tight(fee-Q(1, 10**9)) == j-1
    assert not available(1, 0, Q(1))
    for fee in (Q(1, 4), Q(1, 3), Q(1, 2), Q(9, 10), Q(99, 100), Q(999, 1000)):
        h = tight(fee)
        for n in sorted({0, h//2, h, h+1, 64}):
            assert optimal(n, fee, True) == 1
            assert optimal(n, fee, False) == Q(1, 2**min(n, h))
        print("fee", fee, "tight rounds", h, "delayed survival at 64", optimal(64, fee, False))

    # Independent direct enumeration, no prefix pruning. All fixed blind
    # schedules at fee 99/100 have one successful length-nine input word.
    words = list(product(SIGNS, repeat=9))
    for plan in words:
        wins = 0
        for inputs in words:
            s = 0
            for k, (a, b) in enumerate(zip(inputs, plan), 1):
                s += a+b
                if 2*k*(2*k+1) <= 100*s*s:
                    break
            else:
                wins += 1
        assert wins == 1
    print("fixed plan and input pairs", len(words)**2)


if __name__ == "__main__":
    main()
