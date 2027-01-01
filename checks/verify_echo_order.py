"""Exact count-law checks and a conservative finite-horizon comparison."""
from fractions import Fraction as Q
from math import comb, prod, exp

P = Q(3,13)


def pattern(n, j, a, b):
    # a specified redraws, b specified survivors, conditional on count j.
    return Q(comb(j,a)*comb(n-j,b), comb(n,a+b)*comb(a+b,a))


def pair(m):
    n, r = 13*m+1, 3*m
    q = Q(3,10*n+3)
    for a,b in ((1,0),(0,1),(2,0),(1,1),(0,2),(3,0)):
        prob = q*pattern(n,n,a,b)+(1-q)*pattern(n,r,a,b)
        excess = Q(300,2197*(n-2)) if a == 3 else 0
        assert prob == P**a*(1-P)**b + excess
    assert q*(n-r)**2 == n*P*(1-P)+P**2


def perturb(n,k):
    assert n >= 13*(k+1)
    r = 3*(n+1)//13
    nodes = range(r,r+k+1)
    eps = Q(prod(range(1,k+1)),(n+1)*(4*n)**k)
    change = {n:eps}
    for j in nodes:
        weight = prod(Q(n-i,j-i) for i in nodes if i != j)
        change[j] = -eps*weight
        assert comb(n,j)*P**j*(1-P)**(n-j)+change[j] >= 0
    for a in range(k+1):
        for b in range(k+1-a):
            assert sum(v*pattern(n,j,a,b) for j,v in change.items()) == 0
    assert sum(v*pattern(n,j,k+1,0) for j,v in change.items()) > 0


if __name__ == '__main__':
    for m in (*range(1,101),270000):
        pair(m)
    for k in range(1,11):
        for n in (13*(k+1),13*(k+1)+1,40*(k+1)):
            perturb(n,k)
    n,t = 3510001,10**8
    loss = 5*t*exp(-n/135200)
    intact = exp(-3*t/(10*n+3))
    print('independent failure upper',loss,'no global redraw upper',intact)
    assert loss < 0.003 and intact < 0.0002
