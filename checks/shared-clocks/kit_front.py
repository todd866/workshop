"""Independent event exploration for KIT_FRONT.md. Python 3.10+, no -O."""
from fractions import Fraction as Q
from functools import cache
from itertools import permutations, product
from kit_dock import TAGS, cycle
from kit_reserve import pulse

if not __debug__:
    raise RuntimeError("Assertions required")


@cache
def frames(t):
    moves = [f[2] for f in cycle(t)]
    result, counts = [], [0, 0, 0]
    for k in range(45):
        site = moves[k % 9]
        assert counts[site] == min(counts)
        result.append((site, *counts[:2]))
        counts[site] += 1
    return result


def ledger(x, q):
    # Execute high and catch-up separately. Check both moving accounts,
    # base YY gate, stock conservation and the claimed rotation.
    stock, leaders = [x, 1-x], []
    for n in range(14):
        assert stock == [(x-n*q) % 1, 1-(x-n*q) % 1]
        cost = [q, 1-q]
        who = next(i for i in range(2) if stock[i] >= cost[i])
        leaders.append(who)
        stock[who] -= cost[who]
        assert pulse(0, 7, who) == (3, 1)
        gap = (2*who-1) % 3
        assert pulse(gap, 3, who)[0] is None
        assert pulse(gap, 3, 1-who) == (7, None)
        stock[1-who] += 1-cost[1-who]
        assert sum(stock) == 1 and min(stock) >= 0 and max(stock) <= 1
    return tuple(leaders)


def duties(i, j):
    out = []
    for k, q, x, dx, dq in [(0, Q(1,2), Q(2*i+1,4), Q(1,10), Q(1,100)),
                             (1, Q(2,5), Q(2*j+1,10), Q(3,100), Q(1,200))]:
        words = ledger(x, q)
        for sx, sq in product((-1, 0, 1), repeat=2):
            assert ledger(x+sx*dx, q+sq*dq)[:11] == words[:11]
        for n in range(11):
            left = (i+n) % 2 == 1 if k == 0 else (j-2*n) % 5 >= 2
            assert words[n] == int(not left)
        out.append(words)
    return tuple(out)


def veto(f, g, side, duty):
    site = f[0]
    if site == 2:
        return False
    own, other = f[1+site], g[1+site]
    assert abs(own-other) <= 1
    return own > other or (own == other and duty[site][own] != side)


def explore(tags, links):
    # One or two simultaneous warm offers. Freeze at the first acceptance
    # or two-way veto. Unrelated choices before that event are all explored.
    stack, seen, ends = [(0,)*len(tags)], set(), set()
    while stack:
        cuts = stack.pop()
        if cuts in seen:
            continue
        seen.add(cuts)
        f = [frames(t)[z] for t, z in zip(tags,cuts)]
        blocked, done = [False]*len(f), False
        for k, word in enumerate(links,1):
            l, r = f[0], f[k]
            a, b = veto(l,r,0,word), veto(r,l,1,word)
            blocked[0] |= a
            blocked[k] = b
            counts = [min(l[p],r[p]) for p in (1,2)]
            if a and b:
                assert l[1] == r[1] == l[2] == r[2]
                assert tags[0][0] != tags[k][0]
                ends.add((k,counts[0]))
                done = True
            if min(counts) >= 11:
                assert tags[0][0] == tags[k][0]
                ends.add((k,11))
                done = True
        if done:
            continue
        assert not all(blocked)
        for u, stop in enumerate(blocked):
            if not stop:
                more = list(cuts)
                more[u] += 1
                stack.append(tuple(more))
    assert ends
    return ends, len(seen)


def main():
    table, sizes = {}, [0,0]
    for key in product(range(2),range(5)):
        duty, results = duties(*key), {}
        for t,u in product(TAGS,repeat=2):
            ends, states = explore((t,u),(duty,))
            sizes[0] += states
            (end,) = ends
            n = end[1]
            assert results.setdefault((t[0],u[0]),n) == n
        table[key] = [results[p] for p in permutations(range(3),2)]
        print(key, table[key], min(table[key]), max(table[key]))
    assert table[1,2] == [6,5,9,5,8,7]
    assert [sum(2*min(v) >= c for v in table.values()) for c in range(5,12)] == [3,3,2,2,1,1,0]
    word = duties(1,2)
    lookup = dict(zip(permutations(range(3),2),table[1,2]))
    for labels in product(TAGS,repeat=3):
        ends, states = explore(labels,(word,word))
        sizes[1] += states
        for k,n in ends:
            assert n == lookup.get((labels[0][0],labels[k][0]),11)
    print("pair and fork configurations", 360, 216, "event states", sizes)
    for a,b,c in product(range(3),range(3),range(5,11)):
        paid, marker = c, b
        for attempt in range(3):
            assert paid >= c
            paid -= c
            n = lookup.get((a,marker),11)
            paid = 2*n  # any excess from the previous attempt was exported
            if n == 11:
                break
            marker = (marker+1)%3
        assert marker == a and paid >= 2*c+2
    print("54 adaptive accounts passed")


if __name__ == "__main__":
    main()
