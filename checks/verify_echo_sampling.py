"""Finite draws under the same fitness, pairing and mutation law."""
from verify_echo_contacts import base, mu, score, Q
from math import comb


def sign(i,mask):
    return (-1)**((i & mask).bit_count())


def check_masks():
    masks = [k for k in range(1,32) if sign(21,k)==sign(22,k)]
    assert len(masks)==15
    assert [sum(sign(21,k) for k in masks if k.bit_count()==n)
            for n in range(1,6)] == [-1,-2,2,1,-1]
    for i in range(32):
        assert 1+sum(sign(i,k)*sign(21,k) for k in masks)==16*int(i in (21,22))
        for k in masks:
            flips = sum(sign(i^bit,k)!=sign(i,k) for bit in (1,2,4,8,16))
            assert flips==k.bit_count()
    return masks


def check_draws():
    for n in (2,5,100):
        for q in (Q(0),Q(1,100),Q(1,2),Q(3,5),Q(1)):
            h = sum(comb(n,j)*q**j*(1-q)**(n-j)*j*(n-j) for j in range(n+1))
            assert h == n*(n-1)*q*(1-q)
    for j in range(101):
        y = Q(j,100)
        m = int(j>=60)
        assert 2*(y-m)<=5*y*(1-y) and 3*(m-y)<=5*y*(1-y)


if __name__ == "__main__":
    masks = check_masks()
    check_draws()
    weights = [base+score(i,x) for i in range(32) for x in (0,1)]
    eps = Q(592,10**6)
    assert max(weights)/min(weights) < 1+eps
    assert Q(99,100)*(1+eps)<Q(991,1000)
    assert 99/(1-99*eps)<Q(526,5)
    assert Q(991,1000)**2500/4 < (Q(421,4)-Q(526,5))*mu/5
    assert Q(421,4)*eps == Q(62308,10**6)
    assert (1-2*mu/5)**2500 < Q(9901,10000)
    assert Q(9901,10000)**1000 + Q(62308,10**6) < Q(624,10000)
    h = Q(421,4)*mu
    low, high = [(1+s*15*Q(624,10000))/16 for s in (-1,1)]
    assert low-Q(5,2)*h>Q(13,10000) and high+Q(5,3)*h<Q(123,1000)
    assert (1+15*Q(62308,10**6))/16+Q(5,3)*h < Q(123,1000)
    assert (1-Q(13,10000))**534 < Q(1,2)
    print("masks",masks,"share",float(low),float(high))
    print("majority",float(low-Q(5,2)*h),float(high+Q(5,3)*h))
