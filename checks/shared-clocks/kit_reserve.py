"""No phase resets. Resident power, first protected pair and small path checks.
Python 3.10 or newer, standard library. Use without -O.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")

EMPTY = -1
# Each pair is (right phase minus left mod 3, code).
# Bits 0 and 1 are the left and right gates. Bit 2 marks a depleted store.
# Thus 3 and 7 represent YY with a full and depleted store, respectively.
MASKS = ((0, 2), (1, 1), (2, 1))


def price(g):
    return 12 + (g & 3).bit_count()


def reserve(g):
    return 6 if g < 4 else 14-price(g)


@cache
def pulse(d, g, side):
    if g == EMPTY:
        return EMPTY, None
    gate = (g >> side) & 1
    if gate and (d if side else -d) % 3 == 1:
        return None, None  # denied, the whole site waits
    draw = 8 if d else 32
    rest = reserve(g) + draw - price(g)
    if rest < 0:
        assert d and g >= 4 and g != 7
        return EMPTY, None
    kept = min(rest, 6)
    label = (g & 3) + 4*(kept < 6)
    assert kept == reserve(label)
    if d:
        assert kept < 6 and g < 4
        return label, None
    assert rest-kept >= 12
    return label, gate


@cache
def act(x, i):
    # On a path a site with a vacant slot has at most one donor.
    z = list(x)
    vacant = source = None
    for k in (i-1, i):
        if k < 0 or k >= len(x):
            continue
        d, g = x[k]
        side = int(i > k)
        if g == EMPTY:
            vacant = k
        new, offer = pulse(d, g, side)
        if new is None:
            return ((x, 4),)
        if offer is not None:
            source = offer
        z[k] = ((d+2*side-1) % 3, new)
    if source is None or vacant is None:
        return ((tuple(z), 4),)
    # The reserve is new. The phase difference is not redrawn.
    return tuple((tuple(z[:vacant]+[(z[vacant][0], (3*source) ^ mask)]
                        + z[vacant+1:]), weight) for mask, weight in MASKS)


def protected(x):
    return any(g in (3, 7) for _, g in x)


def local_controls():
    for d, g, side in product(range(3), range(8), range(2)):
        if g == 7 and d:
            continue  # excluded by the protected invariant
        h, offer = pulse(d, g, side)
        if h is None:
            continue
        new = (d+2*side-1) % 3
        if g in (3,7):
            assert h in (3,7) and (new == 0 or h == 3)
        if offer is not None:
            assert d == 0 and h < 4
    for d, g, side in product(range(3), range(8), range(2)):
        if (g >> side) & 1:
            continue
        for _ in range(4):
            g, _ = pulse(d, g, side)
            if g == EMPTY:
                break
            d = (d+2*side-1) % 3
        assert g == EMPTY
    assert all(((3*0) ^ m) != 3 for m, _ in MASKS)
    # Starvation can disappear with a deeper store at the very same price.
    balance = 8
    for d in (0, 1, 2)*4:
        balance = min(8, balance+(8 if d else 32)-12)
        assert balance >= 0
    assert balance == 0
    # No first proposal can create a protected pair from the empty history.
    for ds in product(range(3), repeat=4):
        for i in (1,2,3):
            x = tuple((d,0) for d in ds)
            assert not any(protected(y) for y,_ in act(x,i))


@cache
def places(x, r):
    """Out of 20^r possible proposal/coin strings, stop at first guard."""
    if protected(x):
        return 20**r
    if not r:
        return 0
    # Sites 0 and 4 are the guards. Their proposal branches earn no bound.
    return sum(w*places(y,r-1) for i in (1,2,3) for y,w in act(x,i))


def cold_start():
    a = [places(tuple((d,0) for d in ds),12)
         for ds in product(range(3),repeat=4)]
    lo = Q(min(a), 20**12)
    avg = Q(sum(a), len(a)*20**12)
    assert lo == Q(405707, 7812500000)
    assert avg == Q(377625419, 1265625000000)
    print("before the first guard, within 12 attempts, worst and mean", lo, avg)
    print("memoised states including remaining length", places.cache_info().currsize)
    for n in (4096, 100000):
        # Round the chance of missing every seed UP, once per block.
        unit = 10**18
        for p in (lo, avg):
            miss = unit
            for _ in range(n//5):
                miss = (miss*(p.denominator-p.numerator)+p.denominator-1)//p.denominator
            print(n, "worst" if p == lo else "iid", "lower / 10^18", unit-miss)
            limit = {(4096,lo): 4, (4096,avg): 21,
                     (100000,lo): 64, (100000,avg): 99}[n,p]
            assert 100*(unit-miss) > limit*unit


def three_sites():
    # Exact absorbing probabilities bounded by forward mass. In the
    # protected class we need no more information to decide eventual spread.
    live = {((d,0),(e,0)): 1 for d,e in product(range(3),repeat=2)}
    good, dead, total = 0, 0, len(live)
    for _ in range(768):
        good, dead, total = 12*good, 12*dead, 12*total
        nxt = defaultdict(int)
        for x, mass in live.items():
            for i in range(3):
                for y, w in act(x,i):
                    if protected(y):
                        good += mass*w
                    elif all(g == EMPTY for _, g in y):
                        dead += mass*w
                    else:
                        nxt[y] += mass*w
        live = nxt
        assert good + dead + sum(live.values()) == total
    unit = 10**10
    a = unit*good//total
    b = unit - unit*dead//total
    print("three sites, eventual first protected pair / 10^10", a, b)
    assert b-a <= 2 and a > 0 and b < unit


if __name__ == "__main__":
    local_controls()
    cold_start()
    three_sites()
    print("OK. Resident-only supply, no probes or phase redraws.")
