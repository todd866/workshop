"""Exact assembly and branching comparisons. Python 3.10+, assertions enabled."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, combinations
from math import prod

words = list(product((0, 1), repeat=4))
loop = Counter(tuple(z[i] ^ z[i-1] for i in range(4)) for z in words)
assert len(loop) == 8 and all(loop[x] == (2 if sum(x)%2 == 0 else 0) for x in words)
for j in combinations(range(4), 3):
    assert set(Counter(tuple(x[i] for i in j) for x in loop).values()) == {1}
    assert len({tuple(x[i] for i in j) for x in loop}) == 8


def opens(x, y):
    return x[0] == x[1] == y[0] and x[2] == x[3] == y[2]


def weight(x, good):
    return 2 if (sum(x)%2 == 0) == good else 1


def union(types):
    count = 0
    for rows in product(words, repeat=3):
        if any(opens(rows[i], rows[i-1]) for i in range(3)):
            count += prod(weight(x, g) for x, g in zip(rows, types))
    return Q(count, 24**3)


p = [Q(415,3456), Q(137,864), Q(169,864), Q(25,108)]
for t in product((False, True), repeat=3):
    assert union(t) == p[sum(t)]
for sign in (0, 1):
    hist = Counter(sum(sum(x)%2 == sign for x in g) for g in product(words, repeat=3))
    assert [hist[i] for i in range(4)] == [512, 1536, 1536, 512]
w = [Q(x, 100) for x in (29,41,53,67)]
gate = Q(99,100)**3
fresh = 2*(sum(hist[i]*w[i] for i in range(4))/4096+Q(100,100000))
assert fresh == Q(947,1000)
for i, v in enumerate(p):
    prob = gate*(1-(1-v-Q(1,1000))**2)
    assert prob <= Q([222,286,345,400][i],1000)
    assert prob*(w[i]+fresh) <= Q(99,100)*w[i]
    print(i, v, "weighted contraction at most", float(prob*(w[i]+fresh)/w[i]))
assert gate*100+fresh < 99
assert 3*gate*(1-(1-p[-1])**2) > 1
print("16 assemblies, 8192 independent triples and 32768 sign tables checked")
