"""Exact cyclic continuation tests in units of one hundredth of a surplus unit."""
from itertools import product
from fractions import Fraction as F
from math import gcd


def check_word(word, cost):
    n = len(word)
    changes = [word[i] != word[i-1] for i in range(n)]
    # Positive scaling by 100 * (10^n-9^n)/10 for the initial value.
    for owner in (0, 1):
        g = [(700 if bit==owner else -500)-cost*flip
             for bit,flip in zip(word,changes)]
        val = sum(9**j*10**(n-1-j)*x for j,x in enumerate(g))
        start = val
        for x in g:
            if val <= 0:
                return None
            val, rem = divmod(10*val-(10**n-9**n)*x, 9)
            assert rem == 0
        assert val == start
    return F(sum(changes),n)


def check():
    total = 0
    for cost, k in [(10,3),(50,2),(69,2),(71,None)]:
        best = None
        for n in range(1,13):
            for word in product((0,1),repeat=n):
                rate = check_word(word,cost)
                total += 1
                if rate is not None:
                    assert k and rate >= F(1,k)
                    if rate == F(1,k):
                        assert all(word[i]!=word[i-k] for i in range(n))
                    best = rate if best is None else min(rate,best)
        assert best == (F(1,k) if k else None)
        assert (check_word((0,1),cost) is not None) == (cost<69)
        winners = set()
        for m in range(2,61):
            for p in range(1,m):
                if gcd(p,m)!=1:
                    continue
                for offset in (0,1):
                    word = [(offset+2*i*p)%(2*m)<m for i in range(m)]
                    rate = check_word(word,cost)
                    if rate is not None:
                        assert rate==2*F(min(p,m-p),m)
                        if rate==best:
                            winners.add(F(p,m))
        assert winners == ({F(1,2*k),1-F(1,2*k)} if k else set())
        print(cost, sorted(winners))
    print(total, "word-price combinations passed")


if __name__ == "__main__":
    check()
