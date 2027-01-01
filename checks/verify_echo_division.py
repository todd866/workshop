"""Conserved copies, binary division and the accuracy of a uniformly sampled lineage."""
from fractions import Fraction as F
from functools import lru_cache
from verify_echo_turnover import u, single, many
from verify_echo_expiry import q, premium, expiry


def weight(r, j):
    return q*u**(j-1)*premium(r**j)/2**j


def tail(r, j):
    return q*u**(j-1)/2**j/5000*(75*r**j/(1-u*r/2)-17/(1-u/2))


def balanced(r, n):
    j = 1
    value = F(0)
    while 2**j < n:
        value += 2**j*weight(r, j)
        j += 1
    return value+n*tail(r, j)


def check(r):
    end = expiry(r)[0]
    last = 0
    for j in range(1, end+3):
        assert tail(r, j) == weight(r, j)+tail(r, j+1)
        if tail(r, j) > 0:
            last = j
    assert last <= end

    @lru_cache(None)
    def tree(n, j):
        # Every integer split of a parent's stock, including complete clumping.
        if not n:
            return F(0)
        if j > end:
            return tail(r, j)
        return max((int(i > 0)+1)*weight(r, j)+tree(i, j+1)+tree(n-i, j+1)
                   for i in range(n//2+1))

    for n in range(1, 33):
        best = balanced(r, min(n, 2**last))
        assert tree(n, 1) == best
        assert balanced(r, n) <= best
        assert tail(r, 1) == single(r, F(1, 2))
        if n <= 16:
            assert many(r, F(1, 2), n) <= best
    print('rho', r, 'last useful age', end, 'last split', last, 'stock', 2**last,
          'best', float(balanced(r, 2**last)))
    if r == F(3, 4):
        for n in (1, 4, 8, 16, 32, 48, 64, 128):
            print(n, *(float(x) for x in (balanced(r, n), many(r, F(1, 2), n), balanced(r, min(n, 2**last)))))
        assert last == 4 and end == 5
        assert tail(r, 4) > 0 > tail(r, 5)
        assert balanced(r, 16) > many(r, F(1, 2), 16)
        assert balanced(r, 64) < many(r, F(1, 2), 64)
        print('first random win', next(n for n in range(1, 65)
              if many(r, F(1, 2), n) > balanced(r, n)))
        print('marginal per refresh', *(float(tail(r, j)/q) for j in range(1, 7)))


if __name__ == '__main__':
    for r in map(F, ('0.2', '0.5', '0.75', '0.9', '0.95')):
        check(r)
