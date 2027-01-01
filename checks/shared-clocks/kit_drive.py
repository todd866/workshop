"""Exact checks for KIT_DRIVE.md. Standard library only, no random draws."""
from collections import deque
from fractions import Fraction as F
from functools import cache
from itertools import islice, product
from math import gcd
import sys

if not __debug__:
    raise RuntimeError("enable assertions")

LOADS = ((2, 1), (3, 1), (5, 2))
EMPTY = -1


def price(g):
    return 12 + (g & 3).bit_count()


def reserve(g):
    return 6 if g < 4 else 14-price(g)


def contact(x, side, load):
    """Gap = right phase minus left. Low bits encode waits, bit 2 depletion."""
    gap, g, bank = x
    newgap = (gap + (1 if side else -1)) % 3
    failure = ((newgap, EMPTY, None), None)
    veto = (None, None)
    if g == EMPTY:
        return failure
    wait = (g >> side) & 1
    if wait and gap == (1 if side else 2):
        return veto
    q, k = load
    cost = (k, q-k)[side]
    if gap == 0:
        if bank is not None:
            if bank[side] < cost:
                return veto if wait else failure
            bal = list(bank)
            bal[side] -= cost
            bank = tuple(bal)
        return (newgap, g & 3, bank), wait
    if reserve(g)+8 < price(g):
        return failure
    if bank is None:
        bank = ((q-1, 0), (0, q-1))[side]
    else:
        bal = list(bank)
        bal[side] = min(q-1, bal[side]+q-cost)
        bank = tuple(bal)
    return (newgap, g | 4, bank), None


@cache
def one(x, side, load):
    result = contact(x, side, load)
    if "--cross-check" in sys.argv:
        from kit_load import one as reference
        assert result == reference(x, side, load)
    return result


def protected(edge):
    return edge[1] in (3, 7)


def cold(phases):
    return tuple(((b-a) % 3, 0, None) for a, b in zip(phases, phases[1:]))


def fire(x, i, sector, loads=LOADS, mutate=True):
    """0 expensive, 1 cheap faithful, 2 cheap flip far, 3 price 20 faithful."""
    y = list(x)
    donor = target = None
    for j in (i-1, i):
        if not 0 <= j < len(x):
            continue
        side = int(i != j)
        if x[j][1] == EMPTY:
            target = (j, side)
        edge, signal = one(x[j], side, loads[j])
        if edge is None:
            return x, False
        y[j] = edge
        if signal is not None:
            g = x[j][1]
            donor = signal, reserve(g) + 32 - price(g) - 6
    if donor is not None and target is not None:
        bit, spare = donor
        j, side = target
        if spare >= (21, 12, 12, 20)[sector]:
            mask = (1 << (1-side)) if sector == 2 and mutate else 0
            y[j] = y[j][0], (3*bit) ^ mask, None
    assert all(not protected(a) or protected(b) for a, b in zip(x, y))
    return tuple(y), True


def local_cases():
    """All one-edge states reachable from any cold gate, each q <= 12."""
    count = 0
    for q in range(2, 13):
        for k in range(1, q):
            if gcd(k, q) > 1:
                continue
            load = q, k
            seen = set(product(range(3), range(4), [None]))
            todo = deque(seen)
            while todo:
                x = todo.popleft()
                count += 1
                moves = [one(x, side, load) for side in (0, 1)]
                assert any(y is not None for y, _ in moves)
                for side, (y, _) in enumerate(moves):
                    if not (x[1] & (1 << side)):
                        e = x
                        for _ in range(4):
                            e, _ = one(e, side, load)
                            assert e is not None
                            if e[1] == EMPTY:
                                break
                        assert e[1] == EMPTY
                    if y is None:
                        continue
                    if protected(x):
                        assert protected(y)
                    if y[1] != EMPTY and y not in seen:
                        seen.add(y)
                        todo.append(y)
            # Check leadership from every protected state over all continuations.
            for side in (0, 1):
                layer = {(x, 0) for x in seen if protected(x)}
                for _ in range(2*q+5):
                    nxt = set()
                    for x, count_i in layer:
                        for i in (0, 1):
                            y, sale = one(x, i, load)
                            if y is None or (sale == 1 and i == side):
                                continue
                            assert count_i+(i == side) <= q+2
                            nxt.add((y, count_i+(i == side)))
                    layer = nxt
                    if not layer:
                        break
                assert not layer
    print("one-edge states", count)


def seed():
    assert F(7, 3)*F(21, 20)+F(1, 20) == F(5, 8)*4
    assert F(11, 16)*F(21, 5)+F(9, 80) == 3
    assert F(10, 3)*F(21, 20) == F(7, 2)
    chance = F(1, 4*3*16*27)*F(15, 32)**4*F(7, 32)**2
    assert chance == F(30625, 2**36)
    count = 0
    for offset, loads in product(range(3), product(LOADS, repeat=3)):
        x = cold([offset, (offset+1) % 3, offset, offset])
        for i, gates in zip((1, 1, 1, 2, 1), ((4, 4, 0), (-1, -1, 0),
                                                  (-1, -1, 0), (-1, 1, 0), (3, 1, 0))):
            x, accepted = fire(x, i, 1 if i == 1 else 2, loads)
            assert accepted and tuple(e[1] for e in x) == gates
        count += 1
    print("seed replays", count, "box probability", chance, float(chance))


def graph():
    """Complete local transition graph for four sites, arbitrary dial sectors."""
    states = [tuple((d, 0, None) for d in ds) for ds in product(range(3), repeat=3)]
    ids = {x: j for j, x in enumerate(states)}
    table = []
    for x in states:
        row = []
        for sector in range(4):
            actions = []
            for i in range(4):
                y, _ = fire(x, i, sector)
                if y not in ids:
                    ids[y] = len(states)
                    states.append(y)
                actions.append(ids[y])
            row.append(actions)
        table.append(row)
    print("reachable path states", len(states), "arcs", 16*len(states))
    return states, table


def sweep(sources, row, movers):
    """Every word up to the first occurrence of all required sites, with repeats."""
    full = sum(1 << i for i in movers)
    todo = deque((x, 0) for x in sources)
    seen = set(todo)
    out = set()
    while todo:
        x, m = todo.popleft()
        for i in movers:
            y, new = row[x][i], m | (1 << i)
            if new == full:
                out.add(y)
            elif (y, new) not in seen:
                seen.add((y, new))
                todo.append((y, new))
    return out


def check_sweeps():
    states, table = graph()
    closed, clean = ([r[sector] for r in table] for sector in (0, 1))
    for hold in range(4):
        def exposed(x):
            return any(0 <= j < 3 and x[j][1] != EMPTY and
                       not (x[j][1] & (1 << (1-int(hold != j)))) for j in (hold-1, hold))
        bad = {i for i, x in enumerate(states) if exposed(x)}
        alive = bad
        movers = tuple(i for i in range(4) if i != hold)
        for r in range(1, 4*(3*4+1)+2):
            alive = sweep(alive, closed, movers) & bad
            if not alive:
                break
        assert not alive
        print("held", hold, "sweeps until no exposed E", r)
    pending = {i for i, x in enumerate(states) if all(
        protected(e) or e[1] == EMPTY for e in x) and 0 < sum(map(protected, x)) < 3}
    alive = pending
    for r in range(1, 200):
        alive = sweep(alive, clean, range(4)) & pending
        if not alive:
            break
    assert not alive and r < 4*(4*(5+2+3*4)+1)
    print("sweeps to full occupation after clearance", r, "initial partial states", len(pending))
    return states, table


def setting():
    # Rational periods for an exact finite prefix. Continuous initial phases
    # and speeds in a neighbourhood give the same strict comparisons.
    motor = [F(417, 100), F(101, 100), F(41, 10), F(407, 100)]
    # Distinct thousandth offsets preclude collisions of centisecond periods.
    nxt = [F(j, 1000) for j in (3901, 202, 2703, 1104)]
    shutter = [F(97), F(91), F(101), F(107)]
    start = [F(19, 20), F(1, 5), F(1, 8), F(9, 10)]
    dial = [F(293), F(311), F(337), F(347)]
    sector = [F(3, 8), F(3, 8), F(21, 40), F(3, 8)]
    return motor, nxt, shutter, start, dial, sector


def drive():
    motor, nxt, shutter, start, dial, sector = setting()
    for _ in range(40000):
        t = min(nxt)
        assert nxt.count(t) == 1
        i = nxt.index(t)
        nxt[i] += motor[i]
        sh, gate = (start[i]+t/shutter[i]) % 1, (sector[i]+t/dial[i]) % 1
        assert (2*sh) % 1 and (4*gate) % 1
        if sh >= F(1, 2):
            continue
        yield t, i, int(4*gate)


def autonomous(mutate):
    x = cold((0, 1, 0, 0))
    offers = []
    leaders = [set() for _ in x]
    when = None
    counts = [0]*4
    for t, i, sector in drive():
        offers.append(i)
        y, moved = fire(x, i, sector, mutate=mutate)
        if when is not None and moved:
            counts[i] += 1
            for j in (i-1, i):
                if 0 <= j < 3 and x[j][0] == 0:
                    leaders[j].add(i)
            assert all(abs(a-b) <= 2 for a, b in zip(counts, counts[1:]))
        x = y
        if when is None and all(map(protected, x)):
            when = t
        if all(g == EMPTY for _, g, _ in x) or min(counts) >= 12:
            break
    assert offers[:5] == [1, 1, 1, 2, 1]
    print("errors", mutate, "full by", when, "gate codes", [e[1] for e in x],
          "moves after takeover", counts, "leaders", leaders)
    if mutate:
        assert when is not None and min(counts) >= 12 and all(len(v) == 2 for v in leaders)
    else:
        assert when is None and all(g == EMPTY for _, g, _ in x)


def resolve(states, table):
    """One open set of clock phases drives every reachable state to an outcome."""
    def kind(x):
        if all(map(protected, x)):
            return 1
        if all(g == EMPTY for _, g, _ in x):
            return -1
        return 0
    types = [kind(x) for x in states]
    assert all(types[k] == types[j] for j, row in enumerate(table)
               if types[j] for actions in row for k in actions)
    # Track the image as a set and the original eager launches individually.
    partial = {j for j, status in enumerate(types) if not status}
    starts = list(range(27))
    perfect = starts[:]
    for k, (t, i, sector) in enumerate(drive(), 1):
        starts = [table[j][sector][i] for j in starts]
        perfect = [table[j][1 if sector == 2 else sector][i] for j in perfect]
        partial = {table[j][sector][i] for j in partial}
        partial = {j for j in partial if not types[j]}
        if not partial:
            break
    assert not partial
    assert k == 548 and t == F(630003, 1000)
    assert sum(types[j] == 1 for j in starts) == 15
    assert all(types[j] == -1 for j in perfect)
    print("resolution", k, t, "eager winners", sum(types[j] == 1 for j in starts),
          "of", len(starts))
    print("faithful only from eager", [sum(types[j] == a for j in perfect)
                                       for a in (-1, 0, 1)])


def stability(end, size):
    """Enclose all crossings on a closed parameter box using rational intervals."""
    p, first, s, h, d, z = setting()
    radius = F(1, 10**7)
    events = []
    for i in range(4):
        for k in range(1800):
            t = first[i]+k*p[i]
            a, b = t-(k+1)*radius, t+(k+1)*radius
            if a > end:
                break
            assert 0 < a and b < end
            bands = []
            for m, phase, period in ((2, h[i], s[i]), (4, z[i], d[i])):
                lo = m*(phase-radius+a/(period+radius))
                hi = m*(phase+radius+b/(period-radius))
                assert lo//1 == hi//1 and lo % 1 and hi % 1
                bands.append((lo//1) % m)
            events.append((a, b, t, i, *bands))
        else:
            raise AssertionError("missing next crossing")
    events.sort()
    assert all(u[1] < v[0] for u, v in zip(events, events[1:]))
    word = [(t, i, side) for a, b, t, i, blocked, side in events if not blocked]
    assert len(word) == size
    assert word == list(islice(drive(), size))
    print("radius", radius, "raw crossings", len(events), "offers", len(word))


def payout(old, new, mover, sector, accepted):
    """Actual surplus after any sale, credited only to the firing site."""
    if not accepted:
        assert old == new
        return 0
    money = 0
    for j in (mover-1, mover):
        if not 0 <= j < 3:
            continue
        gap, g, _ = old[j]
        if g == EMPTY and new[j][1] != EMPTY:
            money -= (21, 12, 12, 20)[sector]
        elif g != EMPTY and gap == 0 and new[j][1] != EMPTY:
            money += reserve(g)+32-price(g)-6
    assert 0 <= money <= 40
    return money


def contest():
    """FF, FA, AF, AA. The first letter belongs to site 1, the second to 2."""
    word = list(islice(drive(), 900))
    end = word[-1][0]+F(1, 2000)
    stability(end, 900)
    print("extended cut", end)
    streams, winners = [], []
    starts = list(product(range(3), repeat=3))
    for w, v in product((False, True), repeat=2):
        enabled = (False, w, v, False)
        rows = [[0]*4 for _ in word]
        wins = set()
        for ds in starts:
            x = tuple((gap, 0, None) for gap in ds)
            for j, (_, i, sector) in enumerate(word, 1):
                y, moved = fire(x, i, sector, mutate=enabled[i])
                rows[j-1][i] += payout(x, y, i, sector, moved)
                x = y
                if j == 548:
                    if all(map(protected, x)):
                        wins.add(ds)
                    else:
                        assert all(g == EMPTY for _, g, _ in x)
        streams.append(rows)
        winners.append(wins)
    assert not winners[0] and not winners[2]
    assert winners[1] == winners[3] and len(winners[1]) == 15
    totals = [[0]*4 for _ in streams]
    for j, increments in enumerate(zip(*streams), 1):
        for row, inc in zip(totals, increments):
            for i in range(4):
                row[i] += inc[i]
        (a,b), (c,d), (e,f), (g,h) = [r[1:3] for r in totals]
        if j == 548:
            assert totals == [[20,836,144,0], [1704,4384,1518,374],
                              [20,836,144,0], [1824,3568,1423,295]]
            print("terminal receipts FF FA AF AA", totals)
        if j >= 104:
            # The pooled selection numerator divided by p(1-p) is affine
            # in p, so testing both endpoint limits proves positivity.
            assert d+e > a+b and g+h > c+f
            assert (d-c)+(e-f) < 0
            assert a == e and b == f and 0 < g < c and d > b > 0 and h > f
            assert c+d > g+h
    print("797 prefix tests, identical winning sets for FA and AA")


if __name__ == "__main__":
    seed()
    local_cases()
    stability(F(6300035, 10000), 548)
    contest()
    resolve(*check_sweeps())
    autonomous(True)
    autonomous(False)
    print("distinct contact cases", one.cache_info().currsize)
