"""Exact matching in a local patch of one newcomer pair and N residents."""
from math import comb
from verify_attachment_entry import setup, wins, Q


def other(n,p):
    return sum(comb(n,k)*p**k*(1-p)**(n-k)*Q(2*k,2*k+1)
               for k in range(1,n+1))


def trial(delta,n,price,expected):
    P,S,T,cost = setup(delta,price)
    a,b = Q(1,2**(n+1)),Q(1,2)
    resident = tuple(p-n*c for p,c in zip(P,cost))
    # Even complete separation from siblings after a split allows entry.
    assert wins(tuple(p-a*t for p,t in zip(resident,T)),S)
    def invades(spill):
        return wins(tuple(s+spill*t for s,t in zip(S,T)),resident)
    assert invades(b)
    assert b*other(1,a) == a*other(1,b) == 2*a*b/3
    # At most one other family is available in the smallest patch.
    assert not invades(b*a)
    for N in (expected-1,expected):
        p = other(N,a)
        assert Q(2,3)*N*a*(1-a)**(N-1) <= p <= Q(2,3)*N*a
        assert invades(b*p) == (N == expected)
        # Certify the crossing without needing the full distribution.
        if N < expected:
            assert not invades(b*Q(2,3)*N*a)
        else:
            assert invades(b*Q(2,3)*N*a*(1-a)**(N-1))
    print(float(delta),n,float(price),expected)


if __name__ == '__main__':
    for n,first in ((24,4),(25,5)):
        trial(Q(2,10000000),n,Q(25,10000000),first)
    for n,first in ((22,6),(25,39),(26,75)):
        trial(Q(0),n,Q(1,1000000),first)
