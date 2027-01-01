"""Check the comparison bound and actual port payments with integer charges.

Run python3 -B kit_payroll.py. No simulation of scheduling or physics here.
"""
from itertools import product
from random import Random
from fractions import Fraction

UNIT = 77 * 10000
A, B, HALF, EPS = 5 * UNIT // 7, 8 * UNIT // 11, UNIT // 2, UNIT // 10000
START, PRICE, BILL = 12, 132, 3


def run(x, loads):
    """Left leads when it can pay, ties included. A low clears before reuse."""
    out = []
    for q in loads:
        assert 0 <= x < UNIT and 0 < q < UNIT
        left = x >= q
        right = UNIT - x
        if left:
            # Right catches up.
            x, right = x - q, right + UNIT - (UNIT - q)
        else:
            # Left catches up.
            right, x = right - (UNIT - q), x + UNIT - q
        assert x + right == UNIT and 0 <= x < UNIT
        out.append(int(left))
    assert len(out) % 3 == 0
    return [a | b for a, b in zip(out[::3], out[1::3])], out[2::3], x


def combine(u, v):
    assert len(u) == len(v)
    return [a | b for a, b in zip(u, v)]


def settle(bits, initial=START):
    cash, offers = initial, []
    for n, paid in enumerate(bits, 1):
        cash = min(PRICE + START, cash + 5 * paid - BILL)
        if cash < 0:
            return n, offers, cash
        if cash == PRICE + START:
            cash -= PRICE
            offers.append(n)
    return None, offers, cash


def word(j):
    return int(j % 7 >= 4 or 2 * j % 11 >= 6)


def comparison():
    # Generate the grid guarantees directly from each initial pair of centres.
    inventory = {}
    for c, e in product(range(7), range(11)):
        bits = tuple(int((c-j) % 7 >= 4 or (e-2*j) % 11 >= 6) for j in range(77))
        assert bits not in inventory
        inventory[bits] = (c, e)
    worst, all_bounds = -1, []
    for s in range(77):
        bits = tuple(word(s+j) for j in range(77))
        assert inventory.pop(bits) == ((3-s) % 7, (5-2*s) % 11)
        assert sum(bits) == 53
        cash = 0
        for n, p in enumerate(bits, 1):
            cash += 5*p - BILL
            if -cash > worst:
                worst, all_bounds = -cash, []
            if -cash == worst:
                all_bounds.append((s, n))
        assert cash == 34
    assert not inventory and (worst, all_bounds) == (12, [(22, 9)])
    print("77 grid pairs and 5929 prefix checks: 53 credits, +34 fifths,",
          "reserve", worst, "at", all_bounds)


def constant(q, x=HALF):
    return run(x, [q] * 231)


def controls():
    a, priv_a, xa = constant(A)
    b, priv_b, xb = constant(B)
    assert (xa, xb) == (HALF, HALF)
    assert (sum(a), sum(b), sum(combine(a, b))) == (44, 42, 62)
    assert (sum(priv_a), sum(priv_b)) == (22, 21)
    assert all(combine(a, constant(A, 0)[0]))
    for load in (A, B):
        for flip, offset in product((-1, 1), repeat=2):
            assert constant(load + flip * EPS, HALF + offset * EPS)[:2] == constant(load)[:2]
    for key, bits in (("AA", a), ("BB", b), ("AB", combine(a, b)),
                      ("AA-staggered", combine(a, constant(A, 0)[0]))):
        failed, offers, _ = settle(bits * 4)
        print(key, "77-cycle output", sum(bits), "first unpaid", failed, "offers", offers)
        if key in ("AA", "BB"):
            assert failed is not None and failed <= 77 and not offers
        else:
            assert failed is None and offers and offers[0] <= 308
    # A true state hitting the worst allowed prefix, even with constant loads.
    x, y = 2 * UNIT // 7 + 10 * EPS, 5 * UNIT // 11 - 10 * EPS
    u = constant(A+EPS, x)[0]
    v = constant(B-EPS, y)[0]
    nine = combine(u, v)[:9]
    assert nine == [0,0,0,1,1,1,0,0,0]
    assert settle(nine) == (None, [], 0)
    assert settle(nine, 11) == (9, [], -1)
    print("Actual tight prefix", "".join(map(str, nine)), "ends at 0 fifths")


def selection():
    x = 13 * UNIT // 14
    aa, tickets_a, _ = run(x, [A] * (3*118))
    bb, tickets_b, _ = run(x, [B] * (3*118))
    ab = combine(aa, bb)
    assert settle(aa, 18) == (None, [], 4)
    assert settle(ab, 18) == (None, [118], 12)
    assert (sum(tickets_a), sum(tickets_b)) == (34, 32)
    # Each of the two new positions uses one different private receipt.
    tickets = [0] * sum(tickets_a) + [1] * sum(tickets_b)
    births = [tickets[i] + tickets[j] for i, j in product(range(66), repeat=2) if i != j]
    assert [births.count(k) for k in range(3)] == [1122, 2176, 992]
    p = Fraction(sum(births), 2 * len(births))
    next_share = (1 + 2*p) / 6
    between = Fraction(1, 8)
    within = (p - Fraction(1,2)) / 2
    assert within == -Fraction(1,132)
    assert Fraction(3,2) * (next_share - Fraction(1,4)) == between + within
    assert p < Fraction(1,2) and next_share == Fraction(65,198) > Fraction(1,4)
    print(len(births), "ordered pairs, B among births", p, "overall", next_share)


def perturb():
    rng = Random(20261231)
    for trial in range(96):
        x, y = rng.randrange(UNIT), rng.randrange(UNIT)
        flow = []
        for block in range(8):
            c = (7 * x + HALF) // UNIT
            e = (11 * y + HALF) // UNIT
            def varying(q):
                if trial < 4:
                    return [q + (-1 if (trial >> int(q == B)) & 1 else 1)*EPS] * 231
                return [q + rng.randint(-EPS, EPS) for _ in range(231)]
            u, _, x = run(x, varying(A))
            v, _, y = run(y, varying(B))
            bits = combine(u, v)
            for j in range(77):
                assert u[j] or (c-j) % 7 < 4
                assert v[j] or (e-2*j) % 11 < 6
            assert sum(bits) >= 53
            flow.extend(bits)
        failed, offers, _ = settle(flow)
        assert failed is None and len(offers) >= 2
        assert max(b-a for a, b in zip([0] + offers, offers + [len(flow)])) <= 308
    print("96 continuous account histories, 768 blocks, variable jobs and repeated offers")


if __name__ == "__main__":
    comparison()
    controls()
    selection()
    perturb()
