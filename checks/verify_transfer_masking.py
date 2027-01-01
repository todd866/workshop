"""Check the two 11-pair arrangements and the independent masking channels."""
from collections import defaultdict
from fractions import Fraction as F
from math import comb
from verify_transfer_horizon import events, states
from verify_transfer_instability import swap


def arrangement(sign):
    pairs = []
    for i,j in states:
        if i > j:
            continue
        n = max(0,sign*swap[i,j])
        assert i != j or n % 2 == 0
        pairs.extend([(i,j)]*(n//2 if i == j else n))
    return pairs


def table(pair):
    law = defaultdict(F)
    for w,a,b,i,j in events[pair]:
        assert (a+b)%2 == 0
        law[((i,j).count(1),(i,j).count(2),(a+b)//2)] += w
    assert sum(law.values()) == 1
    return law


def moments(pairs):
    return [sum(w*x[k] for pair in pairs for x,w in table(pair).items())
            for k in range(3)]


def mask():
    law = table((0,2))
    for axis,(a,b) in enumerate([((0,0,4),(1,0,4)),((0,0,4),(0,1,4)),((0,1,3),(0,1,4))]):
        assert tuple(y-x for x,y in zip(a,b)) == tuple(int(k == axis) for k in range(3))
        law[a] -= F(4,64)
        law[b] -= F(4,64)
    assert tuple(64*table((0,2))[x] for x in ((0,0,4),(1,0,4),(0,1,4),(0,1,3),(2,0,3))) == (28,15,9,9,3)
    assert min(law.values()) >= 0 and sum(law.values()) == F(5,8)
    assert (1-F(1,100))**2/8 > F(1,10)


def binomial(n):
    row = [0]+[comb(n,i) for i in range(n+1)]+[0]
    tv = F(sum(abs(a-b) for a,b in zip(row,row[1:])),2**(n+1))
    assert tv == F(comb(n,n//2),2**n) and (n+1)*tv**2 <= 1
    p = F(1,10)
    expected = sum(F(comb(n,i),i+1)*p**i*(1-p)**(n-i) for i in range(n+1))
    assert expected*(n+1)*p == 1-(1-p)**(n+1)


if __name__ == "__main__":
    a,b = arrangement(1),arrangement(-1)
    assert len(a) == len(b) == 11
    assert sorted(sum(a,())) == sorted(sum(b,()))
    print(a,b,moments(a),moments(b))
    assert [x-y for x,y in zip(moments(a),moments(b))] == [0,0,-F(3,8)]
    mask()
    for n in range(129):
        binomial(n)
    # At N=10^6 and B=10000, even one batch gives TV below 0.46.
    assert (F(3,8)+3*F(47,10))*F(317,10000) < F(46,100)
    assert F(47,10)**2 > 22 and F(317,10000)**2 > F(10,10001)
    print("mask and 129 binomial checks passed")
