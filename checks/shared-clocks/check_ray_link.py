"""Exact event integration for CLOCK_RAY_LINK.md. Run with python3 -B."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, groupby

PRICE = Q(3, 4)
LIMIT = Q(128, 255)
JITTER = Q(3, 100)
STAR = Q(62720, 168011)


def exposure(n, groups):
    """A group is (onset, multiplicity). Unused inputs have zero amplitude."""
    assert 0 < sum(c for _, c in groups) <= n
    ends = sorted({a + k for a, _ in groups for k in (0, 1)})
    credit = [Q(0)] * len(groups)
    birth = [None] * len(groups)
    for l, r in zip(ends, ends[1:]):
        on = [int(a <= l < a + 1) for a, _ in groups]
        m = Q(sum(c * b for b, (_, c) in zip(on, groups)), n)
        for i, b in enumerate(on):
            power = ((b + m) / 2) ** 2
            extra = power * (r - l)
            if credit[i] < PRICE <= credit[i] + extra:
                birth[i] = l + (PRICE - credit[i]) / power
            credit[i] += extra
    return birth, credit


def pair(d):
    if d <= Q(4, 15):
        return d / 2
    if d <= Q(4, 7):
        return 59 * d / 48 - Q(7, 36)
    return Q(32, 9) - 16 * d / 3


def late(d):
    if d <= Q(256, 799):
        return 23 * d / 32
    return 1 + (799*d - 256)/289 - (PRICE + 63*d/1024)


def early(d):
    a = PRICE + 1023*d/1024 if d <= Q(256, 1023) else 1 + (1023*d - 256)/961
    b = PRICE + 735*d/1024 if d <= Q(256, 735) else 1 + (735*d - 256)/225
    return a - b


def groups_test():
    grid = {Q(i, 1440) for i in range(1441)}
    grid.update([Q(4, 7), Q(4, 15), LIMIT, STAR, Q(256, 799),
                 Q(256, 1023), Q(256, 735), Q(2)])
    for d in sorted(grid):
        (a, b), work = exposure(2, [(0, 1), (d, 1)])
        assert work == [1 - Q(3, 8)*min(1, d)]*2
        if d <= Q(2, 3):
            assert 0 <= b - a == pair(d) <= min(8*d/9, Q(32, 63))
        else:
            assert a is b is None
        (u, v), m = exposure(16, [(0, 15), (d, 1)])
        (w, z), p = exposure(16, [(d, 15), (0, 1)])
        assert m == p == [1 - Q(k, 512)*min(1, d) for k in (31, 255)]
        assert u is not None and w is not None
        if d <= LIMIT:
            assert v - u == late(d)
            assert abs(w - z) == abs(early(d)) <= d/2 and w - z == early(d)
            assert (late(d) > d) == (d > STAR)
        else:
            assert v is z is None
    for k in range(1, 9):
        b = Q(k, 16)
        end = 1/(2*(1-b*b))
        (u, v), work = exposure(16, [(0, 16-k), (end, k)])
        assert work[1] == PRICE and v == 1 + end
        assert (v - u > end) == (b*b + 4*b < 2)
    print(len(grid), "offsets, both orders and pair. Eight minority sizes.")


def population_test():
    count = 0
    for row in combinations_with_replacement(range(5), 16):
        groups = [(Q(k, 16), len(list(g))) for k, g in groupby(row)]
        births, work = exposure(16, groups)
        loss = 0
        for i, (a, c) in enumerate(groups):
            for j, (b, e) in enumerate(groups):
                assert abs(births[i] - births[j]) <= PRICE*abs(a-b)
                loss += c*e*abs(a-b)
        assert sum(c*h for (_, c), h in zip(groups, work)) == 16 - 3*loss/64
        count += 1
    assert count == 4845
    print(count, "sixteen-port timing profiles, pair contraction and total credit.")


def handoffs():
    d = Q(9, 20)
    assert abs(early(d)) + JITTER < Q(1, 4) and late(d) - JITTER > LIMIT
    for newcomer in (-d, d):
        groups = [(Q(0), 15), (newcomer, 1)]
        for step in range(10):
            births, work = exposure(16, groups)
            if step == 0:
                print("Signed launch, core and newcomer work, next signed gap:",
                      newcomer, *work, births[1] - births[0])
            active = [(t, c) for t, (_, c) in zip(births, groups) if t is not None]
            assert sum(c for t, c in active) == (15 if step and newcomer > 0 else 16)
            groups = [(t + JITTER*((i + step) % 2), 1)
                      for t, c in active for i in range(c)]
            assert max(a for a, _ in groups[:15]) - min(a for a, _ in groups[:15]) <= Q(1, 5)
    assert exposure(16, [(0, 1)])[0] == [None]
    assert exposure(1, [(0, 1)])[0] == [PRICE]


def free_motion():
    H = [[(-1)**(bin(i & j).count("1")) for j in range(16)] for i in range(16)]
    for j in range(16):
        w = [int(i == j) for i in range(16)]
        x = [Q(h, 16) for h in H[j]]
        for i in range(16):
            assert sum(a*b for a, b in zip(H[i], x)) == w[i]
            p, q, u, v = x[i]/2, -x[i]/2, Q(w[i], 2), -Q(w[i], 2)
            assert p+q+u+v == p+q-u-v == 0 and p-q == x[i] and u-v == w[i]
    print("All 16 independent internal velocity changes preserve the specified readings.")


if __name__ == "__main__":
    groups_test()
    population_test()
    handoffs()
    free_motion()
