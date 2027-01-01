"""Check primitive debits, arbitrary balanced orders and independent resets."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations


def pair(s, t):
    return (-1, 12*s) + ((12*t,) if s < 0 else ())


offers = [-1, -1, 1, 1]
paths = Counter(pair(offers[i], offers[j]) for i, j in permutations(range(4), 2))


def step(b, debits, cap):
    for delta in debits:
        b += delta
        if b < 0:
            return None
    return min(cap, b)


def orders():
    for gains in combinations(range(12), 6):
        for drains in combinations([i for i in range(12) if i not in gains], 2):
            yield tuple(pair(1, 1) if i in gains else pair(-1, -1 if i in drains else 1)
                        for i in range(12))


def run(b, seq, cap):
    for x in seq:
        b = step(b, x, cap)
        if b is None:
            break
    return b


def independent():
    counts = {66: 1}
    for t in range(1, 1001):
        nxt = Counter()
        for b, count in counts.items():
            for x, w in paths.items():
                y = step(b, x, 120)
                if y is not None:
                    nxt[y] += count*w
        counts = nxt
        if t in (12, 100, 1000):
            alive = Fraction(sum(counts.values()), 12**t)
            print(t, "independent survival", float(alive))
            assert 0 < alive < 1


def check():
    assert sorted((sum(x), w) for x, w in paths.items()) == [(-25, 2), (-1, 4), (11, 6)]
    ends = Counter()
    for seq in orders():
        assert Counter(seq) == paths
        ends[run(66, seq, 120)] += 1
    assert sum(ends.values()) == 13860 and min(ends) == 66 and max(ends) == 78
    print("balanced terminal range", min(ends), max(ends))
    down = (pair(-1, -1),)*2 + (pair(-1, 1),)*4
    up = (pair(1, 1),)*6
    assert all(run(b, down+up, 120) is None for b in range(66))
    assert all(run(c, up+down+down+up, c) is None for c in range(120))
    assert run(66, up+down+down+up, 120) == 78
    independent()


if __name__ == "__main__":
    check()
