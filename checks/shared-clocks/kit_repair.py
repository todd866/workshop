"""Exact finite reserve checks for KIT_REPAIR.md. Python 3.10+."""
from collections import Counter, deque
from functools import cache
from itertools import product
from kit_dock import TAGS, advances, cycle, dock, winding

if not __debug__:
    raise RuntimeError("Enable assertions")


def gaps(x):
    return x[6][0], x[7][0]


def mask(x):
    a, b = gaps(x)
    return int(bool(a)) + 2*int(bool(b))


def turn(x, s):
    return x[:6] + tuple(((d+s) % 3, 3, None) for d, _, _ in x[6:])


def receipts(pair, unmatched):
    # Only one relevant rung per mover. Ignore the first low if
    # the new rung started unequal and never received its own high.
    a, b = pair
    assert a+b <= 1
    low = a + 2*b
    return unmatched & ~low, int(bool(low and not low & unmatched))


def contacts():
    frames = [(t, f) for t in TAGS for f in cycle(t)]
    live, fail, starts = set(), set(), Counter()
    for (t, a), (u, b) in product(frames, repeat=2):
        x = dock(a, b)
        starts[x] += 1
        if not winding(a[0], b[0]) and t[0] == u[0]:
            live.add(x)
        else:
            fail.add(x)
    assert not live & fail and sum(starts[x] for x in live) == 708
    todo = deque(fail)
    jams = set()
    while todo:
        x = todo.popleft()
        if not advances(x):
            jams.add(x)
        for _, y, _ in advances(x):
            if y not in fail:
                fail.add(y)
                todo.append(y)
    assert not live & fail
    assert all(turn(x, s) in starts for x in jams for s in (1, 2))
    return starts, live, jams, len(fail)


def audit():
    starts, live, jams, size = contacts()
    keys = sorted(set(map(gaps, jams)))
    assert keys == [(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]
    assert sum(starts.values()) == 2916
    print("cold starts", sum(starts.values()), "live states at mount", len(live),
          "failure states", size, "jams", len(jams))

    @cache
    def needed(x, unmatched):
        # Exact worst initial reserve allowing unlimited saving.
        if x in live:
            return 0
        if x in jams:
            y = turn(x, rule[gaps(x)])
            return 2 + needed(y, mask(y))
        values = []
        for _, y, pair in advances(x):
            left, credit = receipts(pair, unmatched)
            values.append(max(0, needed(y, left) - credit))
        return max(values)

    @cache
    def capped(x, unmatched, bank):
        if x in live:
            return True
        if x in jams:
            y = turn(x, rule[gaps(x)])
            return bank >= 2 and capped(y, mask(y), bank-2)
        for _, y, pair in advances(x):
            left, credit = receipts(pair, unmatched)
            if not capped(y, left, min(2, bank+credit)):
                return False
        return True

    histogram, winners = Counter(), set()
    for choice in product((1, 2), repeat=len(keys)):
        rule = dict(zip(keys, choice, strict=True))
        needed.cache_clear()
        table = Counter()
        for x, multiplicity in starts.items():
            table[needed(x, mask(x))] += multiplicity
        histogram[max(table)] += 1
        if max(table) <= 2:
            capped.cache_clear()
            assert table == {0: 2184, 1: 60, 2: 672}
            assert all(capped(x, mask(x), 2) for x in starts)
            for x in jams:
                y = turn(x, rule[gaps(x)])
                assert needed(y, mask(y)) == 0 and capped(y, mask(y), 0)
            winners.add(choice)
            print("winner", choice, "uncapped need", sorted(table.items()),
                  "capped checks", capped.cache_info().currsize)
        if len(set(choice)) == 1:
            assert max(table) == 6
    assert winners == {tuple(b or a or tie for a, b in keys) for tie in (1, 2)}
    assert histogram == {2: 2, 3: 6, 4: 24, 6: 96}
    print("worst required reserve and policy count", sorted(histogram.items()))

    # A directed cycle of waits. Every pair works in isolation.
    tags = [(0, 1, 2), (0, 2, 1), (0, 1, 2)]
    cuts = [next(f for f in cycle(t) if f[0] == (i,)*3)
            for i, t in enumerate(tags)]
    assert [f[2] for f in cuts] == [1, 0, 0]
    for i in range(3):
        prev, curr = cuts[i-1], cuts[i]
        x = dock(prev, curr)
        assert x in live
        assert {v for v, _, _ in advances(x)} == {prev[2]}
    print("ring of three blocked, each isolated pair live")


if __name__ == "__main__":
    audit()
