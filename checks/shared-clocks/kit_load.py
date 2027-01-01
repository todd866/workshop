"""Discrete tank accounting, arbitrary workloads, asynchronous paths and cycles.
Uses the unchanged sum-port rules from kit_reserve.py. Python 3.10+, no -O.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import gcd, lcm, prod
from kit_reserve import EMPTY, MASKS, pulse

if not __debug__:
    raise RuntimeError("Enable assertions")

# A link contains (phase gap, base gate/store code, service state).
# For the exact process state is None before bootstrap and (left, right)
# afterwards. For a uniform lower bound, retain only the first funded leader.
UNKNOWN = 2


def one(edge, side, load):
    d, g, store = edge
    h, donor = pulse(d, g, side)
    if h is None:
        return None, None
    gap = (d+2*side-1) % 3
    empty = (gap, EMPTY, None)
    if h == EMPTY:
        return empty, None
    if load is None:
        if d:
            store = side if store is None else UNKNOWN
        elif store is not None:
            if store == UNKNOWN:
                return UNKNOWN, None
            if store != side:
                return (None, None) if (g >> side) & 1 else (empty, None)
            store = UNKNOWN
    else:
        q, k = load
        if store is None:
            if d:
                store = (q-1, 0) if side == 0 else (0, q-1)
        else:
            bank = list(store)
            need = (k, q-k)[side]
            available = bank[side] + (q if d else 0)
            if available < need:
                return (None, None) if (g >> side) & 1 else (empty, None)
            bank[side] = min(q-1, available-need)
            store = tuple(bank)
            if gap == 0:
                assert sum(store) == q-1
    return (gap, h, store), donor


def event(x, i, loads, loop=False):
    # A path or simple ring. Unknown continuations contribute zero to the bound.
    z = list(x)
    vacant = source = None
    for j in (i-1, i):
        side = int(i > j)
        if loop:
            j %= len(x)
        if not 0 <= j < len(x):
            continue
        if x[j][1] == EMPTY:
            vacant = j
        y, offer = one(x[j], side, loads[j])
        if y == UNKNOWN:
            return ()
        if y is None:
            return ((x, 4),)
        z[j] = y
        if offer is not None:
            source = offer
    if vacant is None or source is None:
        return ((tuple(z), 4),)
    return tuple((tuple(z[:vacant]+[(z[vacant][0], (3*source)^mask, None)]
                        + z[vacant+1:]), w) for mask, w in MASKS)


def first_seed():
    @cache
    def count(x, r):
        if any(g in (3,7) for d,g,b in x):
            return 20**r
        if not r:
            return 0
        return sum(w*count(y,r-1) for i in (1,2,3)
                   for y,w in event(x, i, (None,)*4))

    cases = [count(tuple((d,0,None) for d in gaps),12)
             for gaps in product(range(3), repeat=4)]
    print("guard states", count.cache_info().currsize)
    missed = ["".join(map(str,g)) for g,c in zip(product(range(3),repeat=4),cases) if c == 0]
    print("uncertified gap strings", missed)
    assert missed == ["1122"]
    assert Q(sum(cases),81*20**12) == Q(671089,2343750000)
    pairs = [max(cases[i//3],cases[i%81]) for i in range(243)]
    assert Q(min(pairs),20**12) == Q(128983,3906250000)
    assert Q(sum(pairs),243*20**12) == Q(3022634917,7593750000000)
    for n,p in (("six worst", Q(min(pairs),20**12)),
                ("five iid", Q(sum(cases),81*20**12)),
                ("six iid", Q(sum(pairs),243*20**12))):
        print(n, p)
        unit = 10**18
        miss = unit
        size = 5 if n == "five iid" else 6
        for b in range(1,100000//size+1):
            miss = (miss*(p.denominator-p.numerator)+p.denominator-1)//p.denominator
            if b in (4096//size,100000//size):
                print("blocks", b, "lower / 10^18", unit-miss)
        assert unit-miss >= {"six worst":423231634422241383,
                             "five iid":996744619607318178,
                             "six iid":998686547642728861}[n]
    count.cache_clear()


def accounting():
    checked = 0
    for q in range(2,41):
        for k in range(1,q):
            for x in range(q):
                ready = (0,7,(x,q-1-x))
                leader = int(x < k)
                assert one(ready, 1-leader, (q,k))[0] is None
                pending, gift = one(ready, leader, (q,k))
                assert gift == 1 and one(pending, leader, (q,k))[0] is None
                fresh, gift = one(pending, 1-leader, (q,k))
                assert gift is None
                assert fresh == (0,7,((x-k)%q,q-1-(x-k)%q))
                checked += 1
    print("paid two-move exchanges", checked)
    assert checked == 21320


def check_path(loads):
    # Explore every reachable state including failed attempts from all EE starts.
    starts = {tuple((d,0,None) for d in gaps)
              for gaps in product(range(3),repeat=len(loads))}
    seen, todo, wins, prev = set(starts), list(starts), set(), {}
    while todo:
        x = todo.pop()
        if all(g in (3,7) for d,g,b in x):
            wins.add(x)
            continue
        for i in range(len(loads)+1):
            transitions = event(x,i,loads)
            assert sum(w for y,w in transitions) == 4
            for y, w in transitions:
                assert w > 0
                assert all(g not in (3,7) or y[j][1] in (3,7)
                           for j,(d,g,b) in enumerate(x))
                prev.setdefault(y,set()).add(x)
                if y not in seen:
                    todo.append(y)
                    seen.add(y)
    reach, todo = set(wins), list(wins)
    while todo:
        for x in prev.get(todo.pop(),()):
            if x not in reach:
                reach.add(x)
                todo.append(x)
    seeded = {x for x in seen if any(g in (3,7) for d,g,b in x)}
    print("path", loads, "states / seeded / full", len(seen), len(seeded), len(wins))
    assert wins and seeded <= reach
    return len(seen), len(seeded), len(wins)


def loop_test(loads, detail=None):
    """Independent asynchronous state search against the layer formula."""
    n = len(loads)
    qs = [q for q,k in loads]
    period, rectangle = lcm(*qs), prod(qs)
    assert all(0 < k < q and gcd(k,q) == 1 for q,k in loads)

    @cache
    def successors(x):
        out = []
        for i in range(n):
            a,b = (i-1)%n,i
            left,_ = one(x[a],1,loads[a])
            right,_ = one(x[b],0,loads[b])
            if left is not None and right is not None:
                y = list(x)
                y[a], y[b] = left,right
                assert left[1] in (3,7) and right[1] in (3,7)
                out.append(tuple(y))
        return out

    # Every path from a doomed start must end after the same number of moves.
    # No successor of a live start may be terminal.
    distances, live_states = {}, set()
    alive = tight = last = forks = 0
    for seed in product(*(range(q) for q in qs)):
        initial = tuple((0,7,(a,q-1-a)) for a,q in zip(seed,qs))
        jam = None
        for t in range(period):
            leads = [(a-k*t)%q >= k for a,(q,k) in zip(seed,loads)]
            if all(leads) or not any(leads):
                jam = n*t
                break
        if detail is not None:
            detail[seed] = jam
        if jam is None:
            alive += 1
            assert 2*period <= rectangle
            if 2*period == rectangle:
                pair = [a for a,q in zip(seed,qs) if q == 2]
                assert sorted(pair) == [0,1]
                tight += 1
            todo = [initial]
            while todo:
                u = todo.pop()
                if u in live_states:
                    continue
                live_states.add(u)
                nxt = successors(u)
                assert nxt and u not in distances
                todo.extend(nxt)
                forks += len(nxt) > 1
        else:
            last = max(last,jam)
            todo = [(initial,jam)]
            while todo:
                u,d = todo.pop()
                if u in distances:
                    assert distances[u] == d
                    continue
                distances[u] = d
                assert u not in live_states
                nxt = successors(u)
                assert bool(nxt) == (d > 0) and d >= 0
                todo.extend((v,d-1) for v in nxt)
                forks += len(nxt) > 1
    states = len(live_states)+len(distances)
    successors.cache_clear()
    return rectangle,alive,tight,last,states,forks


def loops():
    tiny = [(q,k) for q in range(2,6) for k in range(1,q) if gcd(q,k)==1]
    totals = [0]*6
    for loads in product(tiny,repeat=3):
        result = loop_test(loads)
        totals = [a+b for a,b in zip(totals,result)]
    print("triangle loads",len(tiny)**3,"seeds/live/tight/sum-max/states/forks",totals)
    assert totals == [46656,4884,156,17424,116640,0]
    details = {}
    loop_test(((3,1),)*3, details)
    for residue in range(3):
        group = [seed for seed in details if sum(seed)%3 == residue]
        assert len(group) == 9
        for i in range(3):
            assert sorted((s[i],s[(i+1)%3]) for s in group) == list(product(range(3),repeat=2))
        keep = sum(details[s] is None for s in group)
        assert keep == (6 if residue == 0 else 0)
        assert all((details[s] is None) == (len(set(s)) == 3) for s in group)
        print("sum mod 3 / live out of nine", residue,keep)
    for loads,expected in [
        (((2,1),(3,1),(5,2),(7,3)), 0),
        (((2,1),(2,1),(5,2),(7,3)), 70),
        (((2,1),(4,1),(5,2),(7,3)), 0),
        (((3,1),(3,1),(3,1),(3,1)), 36),
    ]:
        r = loop_test(loads)
        print("square",loads,"seeds/live/tight/max/states/forks",r)
        assert r[1] == expected and r[5] > 0


def cold_loop(loads):
    # All gates start E. Ignore absolute phase. For the triangle, two
    # funded YY neighbours cannot both be ready, so repetition suffices.
    assert len(loads) == 3

    @cache
    def moves(x):
        return tuple((y,w) for i in range(3) for y,w in event(x,i,loads,True))

    @cache
    def outcome(x):
        if all(g == EMPTY for d,g,b in x):
            return "empty"
        if not all(g in (3,7) and b is not None for d,g,b in x):
            return "unknown"
        past = set()
        while x not in past:
            past.add(x)
            options = {y for y,w in moves(x) if y != x}
            assert len(options) <= 1
            if not options:
                return "jam"
            x, = options
        return "live"

    mass = {((a,0,None),(b,0,None),((-a-b)%3,0,None)):1
            for a,b in product(range(3),repeat=2)}
    won = dict(empty=0,jam=0,live=0)
    total = 9
    for _ in range(48):
        total *= 12
        won = {name: v*12 for name,v in won.items()}
        more = {}
        for x,v in mass.items():
            for y,w in moves(x):
                kind = outcome(y)
                if kind == "unknown":
                    more[y] = more.get(y,0)+v*w
                else:
                    won[kind] += v*w
        mass = more
        assert sum(won.values())+sum(mass.values()) == total
    print("initial EE triangle",loads,"paths lower / 10^9 at 48 proposals",
          {n:v*10**9//total for n,v in won.items()},"pending",sum(mass.values())*10**9//total,
          "states",moves.cache_info().currsize)
    moves.cache_clear()
    outcome.cache_clear()
    return won["live"],total


if __name__ == "__main__":
    accounting()
    first_seed()
    assert check_path(((2,1),(3,1),(5,2))) == (85340,37320,234)
    loops()
    good,total = cold_loop(((2,1),(2,1),(3,1)))
    assert good*10**9//total == 3251574
    bad,_ = cold_loop(((2,1),(3,1),(5,2)))
    assert bad == 0
    formed,total = cold_loop(((3,1),)*3)
    assert formed > 0
