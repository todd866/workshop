"""Exact finite audit for CLOCK_RAY_FORK.md, Python 3.10+, no packages."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from collections import deque

SIGNS = (-1, 1)
TABLE = dict(R=(1, -1), M=(-1, 1), L=(-1, -1), H=(1, 1))
NAME = {v: k for k, v in TABLE.items()}
WIN = ("RRRR", 7)
COST, LINK = Q(1, 32), Q(1, 12)


def components(word, mask):
    start = 0
    for i in range(4):
        if not mask & (1 << i):
            yield word[start:i+1]
            start = i+1


@cache
def gross(word):
    # Direct lab energies, three equal masses per station, base speed 3.
    m = len(word)
    total = Q(0)
    for inputs in product(SIGNS, repeat=m):
        v = []
        for t, a in zip(word, inputs):
            b = TABLE[t][(a+1)//2]
            v.extend((3, 3+Q(3*a, 2), 3+Q(b, 2)))
        total += (sum(x*x for x in v)-sum(v)**2 / len(v))/2
    total /= 2**m
    bias = word.count("H")-word.count("L")
    scatter = sum(dict(R=4, M=16, L=9, H=9)[t] for t in word)
    assert total == Q(5*m, 4)-Q(scatter+bias**2, 24*m)
    return total


@cache
def accounts(state):
    # Private net proceeds including equal division within each connected part.
    word, mask = state
    out = []
    for block in components(word, mask):
        credit = (gross(block)-(len(block)-1)*LINK)/len(block)
        out.extend(credit-(COST if t in "RM" else 0) for t in block)
    return tuple(out), sum(out)/4


def edits(state):
    word, mask = state
    for i, t in enumerate(word):
        for j in range(2):
            row = list(TABLE[t])
            row[j] *= -1
            yield (word[:i]+NAME[tuple(row)]+word[i+1:], mask), (i,)
    for i in range(3):
        yield (word, mask ^ (1 << i)), (i, i+1)


def graph(states, pool):
    pred = {s: [] for s in states}
    sinks = []
    edges = falls = 0
    for s in states:
        wallet, avg = accounts(s)
        accepted = 0
        for z, users in edits(s):
            other, new = accounts(z)
            if all((1-pool)*(other[i]-wallet[i])+pool*(new-avg) > 0 for i in users):
                pred[z].append(s)
                edges += 1
                accepted += 1
                falls += new < avg
        if not accepted:
            sinks.append(s)
    dist = {WIN: 0}
    queue = deque([WIN])
    while queue:
        z = queue.popleft()
        for s in pred[z]:
            if s not in dist:
                dist[s] = dist[z]+1
                queue.append(s)
    print("pool", pool, "moves", edges, "mean losses", falls, "sinks", len(sinks),
          "can reach winner", len(dist), "max shortest path", max(dist.values()))
    assert (WIN in sinks) == (pool >= Q(2, 3))
    assert (("LHLH", 7) in sinks) == (pool <= Q(8, 9))
    if pool > Q(8, 9):
        assert sinks == [WIN] and len(dist) == 2048 and max(dist.values()) <= 11


def orientations(states):
    # For positive mean changes both endpoint bids must be nonnegative at 8/9.
    # Negating covers the reverse edit, which has the same participating slots.
    forward = {s: [] for s in states}
    margin = Q(100)
    for s in states:
        w, p = accounts(s)
        for z, users in edits(s):
            u, q = accounts(z)
            assert p != q
            if p < q:
                assert all(u[i]-w[i]+8*(q-p) >= 0 for i in users)
                for i in users:
                    margin = min(margin, (u[i]-w[i]+9*(q-p))/10)
                forward[s].append(z)
    assert sum(map(len, forward.values())) == 11264
    assert margin == Q(1, 3840)
    print("minimum endpoint margin at 9/10", margin)
    length = {}
    for s in sorted(states, key=lambda x: accounts(x)[1], reverse=True):
        if not forward[s]:
            assert s == WIN
            length[s] = 0
        else:
            length[s] = 1+max(length[z] for z in forward[s])
    assert max(length.values()) == length[("MMMM", 0)] == 15
    print("longest strict path", max(length.values()),
          "from all disconnected M", length[("MMMM", 0)])


def detuned():
    # Evaluate the larger-spread counterexample again from lab energies.
    def credit(word):
        total = Q(0)
        for inputs in product(SIGNS, repeat=4):
            v = []
            for u, t, a in zip((Q(61,20), Q(59,20), 3, 3), word, inputs):
                b = TABLE[t][(a+1)//2]
                v.extend((u, u+Q(3*a,2), u+Q(b,2)))
            total += (sum(x*x for x in v)-sum(v)**2/12)/2
        pre = (total/16 - 3*LINK)/4
        after = [pre-(COST if t in "RM" else 0) for t in word]
        return (after[0]+9*sum(after)/4)/10
    assert credit("HRRR") - credit("RRRR") == Q(1,1280)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    states = [("".join(t), m) for t in product(TABLE, repeat=4) for m in range(8)]
    best = max(accounts(s)[1] for s in states)
    assert best == Q(107, 96)
    assert [s for s in states if accounts(s)[1] == best] == [WIN]
    print("architectures", len(states), "components", gross.cache_info().currsize)
    rogue, mean = accounts(("HRRR", 7))
    assert rogue[0]-best == Q(1, 64) and best-mean == Q(1, 128)
    detuned()
    orientations(states)
    for pool in [Q(0), Q(2, 3), Q(4, 5), Q(8, 9), Q(9, 10), Q(1)]:
        graph(states, pool)


if __name__ == "__main__":
    main()
