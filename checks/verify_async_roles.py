"""Enumerate legal sequential updates on every odd word through size 16."""
from fractions import Fraction as F
from functools import lru_cache


def tiles(n):
    a, b = 1, 1
    for _ in range(n):
        a, b = b, a+b
    return a


def test(n):
    pairs = [(1 << j) | (1 << ((j+1) % n)) for j in range(n)]

    @lru_cache(None)
    def outcomes(x):
        moves = [x ^ pair for pair in pairs if x & pair == pair]
        if not moves:
            return x.bit_count(), F(x.bit_count() == 1)
        children = [outcomes(y) for y in moves]
        return min(k for k, _ in children), sum(p for _, p in children)/len(children)

    optimal = random = 0
    for x in range(1 << n):
        if x.bit_count() % 2 == 0:
            continue
        word = format(x, f'0{n}b')
        i = word.index('0')
        predicted = sum(len(run) % 2 for run in (word[i:]+word[:i]).split('0'))
        minimum, chance = outcomes(x)
        assert minimum == predicted
        optimal += minimum == 1
        random += chance
    assert optimal == n*tiles(n-2)
    print(n, 'best', F(optimal, 2**(n-1)), 'uniform race', random/2**(n-1))


for n in range(4, 17, 2):
    test(n)
for n in (32, 64, 128):
    print(n, 'best from formula', n*tiles(n-2)/2**(n-1))
