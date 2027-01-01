"""Residual activity after withdrawal in an idealised feedback model."""
from fractions import Fraction as Q
from math import comb

D = 10**24


def step(c,m):
    p = c*m
    return (m+p**3+3*p*p*(1-p))/2


def row(n,p):
    a,b = p.numerator,p.denominator
    den = b**n
    return [D*comb(n,j)*a**j*(b-a)**(n-j)//den for j in range(n+1)]


def check(n):
    kernel = [row(n,step(Q(9,10),Q(i,n))) for i in range(n+1)]
    cols = list(zip(*kernel))
    for exposure in (1,2,4):
        # Independent initial recruitment during exposure.
        mass = row(n,1-Q(1,2)**exposure)
        for _ in range(100):
            mass = [sum(a*b for a,b in zip(mass,col))//D for col in cols]
        assert 0 <= D-sum(mass) < D//10**15
        high = sum(mass[i] for i in range(n+1) if 27*i > 20*n)
        if n == 256:
            bound = {1:(0,1),2:(5037,5038),4:(9369,9370)}[exposure]
            assert bound[0]*D < 10000*high < bound[1]*D-(D-sum(mass))*10000
        print(n,exposure,high/D,1-mass[0]/D)


if __name__ == '__main__':
    c = Q(9,10)
    for m in [Q(20,27),Q(25,27)]:
        assert step(c,m) == m
    assert step(c,Q(1,2)) < Q(1,2) < Q(20,27) < Q(3,4) < step(c,Q(3,4))
    for n in (16,64,256):
        check(n)
