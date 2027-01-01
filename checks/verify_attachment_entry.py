"""Price redundant links and test rare invasion in both directions."""
from verify_sharing_entry import Q, K, matrices, lcm, faster, certify

g = Q(1,8000)
base = 1-g*K


def wins(X,Y):
    den = lcm(*(x.denominator for x in X+Y))
    a,b = [tuple(int(x*den) for x in M) for M in (X,Y)]
    out = faster(a,b)
    certify(a,b) if out else certify(b,a)
    return out


def setup(delta,price):
    P,S,T = matrices(delta)
    cost = tuple((p-t)*g*price/base for p,t in zip(P,T))
    return P,S,T,cost


def test(delta,price):
    P,S,T,cost = setup(delta,price)
    def rare(n):
        return tuple(p-t/2**(n+1)-n*c for p,t,c in zip(P,T,cost))
    def resident(n):
        return tuple(p-n*c for p,c in zip(P,cost))
    outsider = tuple(s+t/2 for s,t in zip(S,T))
    assert wins(outsider,P)
    n = 0
    while any(t/2**(n+2) >= c for t,c in zip(T,cost)):
        n += 1
    assert all(t/2**(n+2)<c for t,c in zip(T,cost))
    peak = 0
    viable = []
    for i in range(n+1):
        if i and wins(rare(i),rare(peak)):
            peak = i
        if wins(rare(i),S):
            viable.append(i)
        assert wins(outsider,resident(i))
    assert all(x>y for x,y in zip(rare(n),rare(n+1)))
    i = n+1
    while wins(rare(i),S):
        viable.append(i)
        i += 1
    assert all(x>0 for x in rare(i))
    assert peak == n
    assert bool(viable) == (price == Q(1,1000000) or
                            (delta > 0 and price == Q(25,10000000)))
    if viable:
        assert viable == list(range(min(viable),i))
    print(float(delta),float(price),peak,(min(viable),max(viable)) if viable else None)
    return peak,viable


if __name__ == '__main__':
    for delta in (Q(0),Q(2,10000000)):
        for price in (Q(1,1000000),Q(25,10000000),Q(1,100000)):
            test(delta,price)
