"""Exact periodic discounted returns for every role cell of rational rotations."""
from fractions import Fraction as F
from math import gcd


def extremes(p, m, a, b):
    # All discontinuities lie on the half-open mesh of width 1/(2*m).
    low, high = None, None
    den = b**m - a**m
    for offset in (0, 1):
        word = [7 if (offset+2*i*p) % (2*m) < m else -5 for i in range(m)]
        # (1-d)*V in units with denominator den, d=a/b.
        num = (b-a)*sum(x*a**j*b**(m-1-j) for j,x in enumerate(word))
        start = num
        for x in word:
            low = num if low is None else min(low, num)
            high = num if high is None else max(high, num)
            num, rem = divmod(b*num-(b-a)*den*x, a)
            assert rem == 0
        assert num == start
    return F(low, den), F(high, den)


def check():
    count = cells = 0
    for m in range(2, 301):
        for p in range((49*m+99)//100, 51*m//100+1):
            if gcd(p, m) != 1:
                continue
            lo, hi = extremes(p, m, 9, 10)
            assert lo > 0 and hi < 2  # complementary return is 2 minus own
            lo, hi = extremes(p, m, 17, 20)
            if 2*p == m:
                assert lo > 0 and hi < 2
            else:
                assert lo < 0 and hi > 2
            count += 1
            cells += 2*m
    assert extremes(1, 2, 5, 7)[0] == 0
    assert extremes(1, 3, 9, 10)[0] < 0
    for d in (F(9,10), F(17,20)):
        worst = (12*d*d-5*d-5)/(1-d*d)
        tail = 12*d**50/(1-d)
        assert (worst > tail if d == F(9,10) else worst < -tail)
    print(count, "rotations,", cells, "phase cells per discount passed")


if __name__ == "__main__":
    check()
