"""Directed bounds on the sign of the mean singleton contrast."""
from fractions import Fraction as Q
from verify_shared_reader import P, T, den, power


def sign(n):
    lo = hi = 0
    for w in P:
        a,b = power(den-int(den*P[w]),n)
        c,d = power(den-int(den*T[w]),n)
        lo += a-d
        hi += b-c
    assert lo > 0 or hi < 0
    print(n,"mean contrast bounds in units of 1/(16*10^24)",lo,hi)
    return 1 if lo > 0 else -1


def check():
    cuts = [0,Q(1,2), Q(999,1000), Q(99999,100000), Q(9999995,10000000),1]
    assert sum(T.values()) == sum(P.values()) == 1
    for w in P:
        j = sum(w)
        assert T[w]-P[w] == (-1)**j*Q(2,10000000)
        assert all(cuts[j] < 1-law[w] < cuts[j+1] for law in (P,T))
    assert len({P[w] for w in P if sum(w)==3}) == 1
    for left,right,s in ((2,31,-1),(32,6943,1),(6944,1586333,-1)):
        assert sign(left) == sign(right) == s
    assert sign(1586334) == 1


if __name__ == '__main__':
    check()
