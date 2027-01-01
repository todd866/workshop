"""Enumerate shared-source portfolios using actual two-offer payments."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from verify_transfer_capital import pair

edges = list(permutations(range(4), 2))
signs = sorted(set(permutations((1, 1, -1, -1))))
scores = [tuple(sum(pair(s[i], s[j])) for s in signs) for i, j in edges]


def returns(group):
    return [sum(scores[i][k] for i in group) for k in range(6)]


def check():
    assert all(sorted(v) == [-25, -1, -1, 11, 11, 11] for v in scores)
    good = {}
    for n in range(1, 13):
        good[n] = [frozenset(g) for g in combinations(range(12), n)
                   if min(returns(g)) >= 0]
    assert {n: len(gs) for n, gs in good.items() if gs} == {9: 4, 11: 12, 12: 1}
    assert all(sorted(returns(g)) == [3]*3+[15]*3 for g in good[9])
    assert all(len({edges[i][1] for i in set(range(12))-g}) == 1 for g in good[9])
    assert all(min(returns(g | {i})) == -10 for g in good[9] for i in set(range(12))-g)
    assert all(sorted(returns(g)) == [12]*6 for g in good[12])
    print("distinct", {n: len(gs) for n, gs in good.items() if gs})
    repeats = Counter()
    for n in range(1, 9):
        for g in combinations_with_replacement(range(12), n):
            if min(returns(g)) >= 0:
                repeats[n] += 1
                assert sorted(returns(g)) == [4]*4+[16]*2
    print("with repeats through eight", repeats)
    assert list(repeats) == [8]


if __name__ == "__main__":
    check()
