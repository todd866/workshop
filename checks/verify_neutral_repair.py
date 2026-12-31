"""Check the actual cyclic updates, including collision and wraparound."""
from itertools import combinations


def tick(x, i, n):
    if x >> i & 1:
        return x ^ (1 << i) ^ (1 << ((i + 1) % n))
    return x


def product(x, n):
    if x.bit_count() == 1:
        return 0
    a, b, c = [i for i in range(n) if x >> i & 1]
    return (b-a)*(c-b)*(n+a-c)


for n in range(3, 17):
    for x in range(1 << n):
        y = x
        for i in range(n-1):
            y = tick(y, i, n)
        assert y == (x.bit_count() % 2) << (n-1)
        if x.bit_count() == 1:
            nexts = [tick(x, i, n) for i in range(n)]
            assert nexts.count(x) == n-1
            assert all(z.bit_count() == 1 for z in nexts)

for n in range(3, 25):
    worst = 0
    for sites in combinations(range(n), 3):
        x = sum(1 << i for i in sites)
        t = product(x, n)
        assert sum(product(tick(x, i, n), n) for i in range(n)) == n*(t-1)
        worst = max(worst, t)
    if n % 3 == 0:
        assert worst == (n//3)**3
        print(n, worst, 'mean site draws at worst three-mismatch start')
