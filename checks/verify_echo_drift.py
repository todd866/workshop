"""Exact joint probabilities for two five-label memory models."""
from fractions import Fraction as F
from itertools import product

labels = range(5)


def channel(t):
    return [[(1 + (4 if i == j else -1)*t)/5 for j in labels] for i in labels]


def check(t, u, v):
    read, older, newer = map(channel, (t, u, v))
    mid, old = channel(v*t), channel(u*v*t)
    past = [[sum(older[i][j]*read[j][z] for j in labels)
             for z in labels] for i in labels]
    pair = [[[sum(newer[h][i]*read[i][y]*past[i][z] for i in labels)
              for z in labels] for y in labels] for h in labels]
    results = []
    for shared in (False, True):
        total = best = vote = 0
        single = [0]*3
        for x, y, z in product(labels, repeat=3):
            mass = [read[h][x]*(pair[h][y][z] if shared else mid[h][y]*old[h][z])/5
                    for h in labels]
            total += sum(mass)
            best += max(mass)
            vote += mass[y if y == z else x]
            for i, j in enumerate((x, y, z)):
                single[i] += mass[j]
        assert total == 1
        assert single == [read[0][0], mid[0][0], old[0][0]]
        assert best == max(single[0], vote)
        results.append(vote)
    independent, drift = results
    assert drift-independent == 4*u*(1-v)*t*t*(3*v-4*t*(1+v))/25
    assert drift-single[0] == 4*t*(-1+v+u*v+u*t*(3*v-4*t))/25
    return single[0], independent, drift


if __name__ == '__main__':
    grid = [F(i, 5) for i in range(6)]
    for args in product(grid, repeat=3):
        check(*args)
    latest, independent, drift = check(*([F(3, 5)]*3))
    assert drift < latest < independent
    print('216 triples, two models, 125 words each. Latest, independent vote, shared vote:')
    print(latest, independent, drift)
