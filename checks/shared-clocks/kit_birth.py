"""Check inherited signs, active pulse choices and invasion. Python 3.10+."""
from fractions import Fraction as Q
from itertools import product
from math import gcd

from kit_recharge import GATES, OWN, T, harvest, jumps, queues

if not __debug__:
    raise RuntimeError("Enable assertions")

MOTIF = tuple(map(int, "00101101"))
assert sum(x << i for i, x in enumerate(MOTIF)) == 180 and T == 108


def slips(p, r):
    actual = sum(jumps(queues(p, r, (OWN, OWN)))) != 0
    assert actual == (p[0] != p[1] and r[0] != r[1])
    return actual


def pay_reads(outcomes):
    r, s, a = 2, 0, 0
    for k, hit in enumerate(outcomes, 1):
        if not r:
            break
        r += 2*hit-1
        a += hit
        overflow = r > 2
        if overflow:
            r -= 1
            s += 1
            assert r == 2 and (k+2) % 2 == s % 2
        assert r+s+k == 2+2*a
        yield k, r, s, overflow


def copies(x, cost, p, delay=False):
    # Full service. Index k+1 in a zero-based list is post k+2.
    pairs, pending = [], None
    for k in range(cost, T+1, cost):
        sample = k+2+int(delay and pending is None)
        child = p ^ (sample % 2), x[k+1]
        if pending is None:
            pending = child
        else:
            pairs.append((pending, child))
            pending = None
    return pairs


def exposed(children):
    return sum(slips(*zip(a, b)) for a, b in children)


def verify_trains():
    for p, r in product(GATES, repeat=2):
        slips(p, r)
    for outcomes in product((0, 1), repeat=12):
        list(pay_reads(outcomes))
    for word, expected in [
        ("01011010", (3, 6)*4), ("00110011", (6, 0)*4), ("00001111", (3, 0)*4)
    ]:
        assert tuple(sum(word[(i+9*(2*j+1)) % 8] != word[(i+9*(2*j+2)) % 8]
                         for j in range(6)) for i in range(8)) == expected
    least, latest, total = 6, 0, 0
    for cut, a, b in product(range(111), range(8), range(8)):
        x = tuple(MOTIF[(k+(a if k < cut else b)) % 8] for k in range(110))
        hist = harvest(x)
        reads = list(pay_reads(u == v for u, v in zip(x, x[2:])))
        assert [r[2] for r in reads] == hist and reads[-1][1] == 0
        assert len(hist) <= 13 and hist[-1] < 18
        latest = max(latest, len(hist))
        for p in range(2):
            cheap, costly = copies(x, 9, p), copies(x, 10, p)
            assert (len(cheap), len(costly)) == (6, 5)
            assert all(l[0] == r[0] == p for l, r in costly)
            assert not exposed(costly) and not exposed(copies(x, 9, p, True))
            least = min(least, exposed(cheap))
        total += 1
    assert total == 7104 and least == 2
    print("cut and offset cases, least exposed, latest stop", total, least, latest)
    assert gcd(113, 127) == 1
    for period in (113, 127):
        rotor = tuple(MOTIF[k % 8] for k in range(period))
        for i in range(period):
            x = (rotor*2)[i:i+110]
            assert exposed(copies(x, 9, 0)) >= 2 and len(harvest(x)) <= 13
    alias = (0, 1)*55
    assert harvest(alias) == list(range(1, 109))


def transmission():
    # Toggle the motif's orientation once per two full services.
    # Choose one of two adjacent positions for the change.
    records, arrivals = set(), set()
    for choice in product((2, 3), repeat=4):
        cuts = [222*j+c for j, c in enumerate(choice)]
        assert min(y-x for x, y in zip(cuts, cuts[1:])) >= 221
        tape = tuple(MOTIF[(i+4*sum(c <= i for c in cuts)) % 8] for i in range(888))
        record, pulses = [], []
        for start in range(0, len(tape), 111):
            x = tape[start:start+111]
            record.extend(copies(x, 10, 0))
            for offset in (-1, 0, 1):
                assert 3 in range(2+offset, 110+offset)
                pulses.append(x[2])
        records.add(tuple(record))
        arrivals.add(tuple(pulses))
    assert len(records) == 1 and len(arrivals) == 16
    print("distinct paid records, distinct transmitted histories", len(records), len(arrivals))


def boundary():
    # Uniform reservation and uniform winner among the remaining cheap bids.
    outcomes = [(a, b) for a, b in product(range(12), repeat=2) if a != b]
    for j in range(12):
        assert Q(sum(b == j for _, b in outcomes), len(outcomes)) == Q(1, 12)
    v = [0]*64+[1]
    for n in range(2048):
        old = v
        v = [0]
        for i in range(1, 64):
            d = 33 if i == 1 else 22
            v.append(27*old[i+1]+d*old[i-1]+(33-d)*old[i])
        v.append(60*old[64])
        assert all(x <= y for x, y in zip(v, v[1:]))
    lower = Q(v[1], 60**2048)
    limit = 1/(1+Q(11, 9)*sum(Q(22, 27)**j for j in range(63)))
    delay = Q(2*9**63, 11**64-9**64)
    assert Q(1315, 10000) < lower < limit and delay < Q(1, 10**6)
    founder = Q(3, 4)*Q(5, 11)*lower
    assert founder > Q(448, 10000)
    print("lower, comparison limit, free delay, mixed start lower",
          *(float(v) for v in (lower, limit, delay, founder)))


if __name__ == "__main__":
    verify_trains()
    transmission()
    boundary()
