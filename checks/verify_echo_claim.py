"""Finite withdrawal followed by a fresh five-phase memory challenge."""
from fractions import Fraction as Q
from math import exp
from random import Random
from verify_defensive_echo import step
from verify_echo_retention import sample, weights


def test_bounds():
    for i in range(1001):
        m = Q(i,1000)
        f = step(Q(9,10),m)
        if m <= Q(3,5):
            assert f <= Q(97,100)*m
        if m >= Q(17,20):
            assert f >= Q(171,200)
    n,w,t = 10**7,1200,100
    low = exp(-.02*n)+w*exp(-2*n*.018**2)+n*.97**w+5*t*exp(-n/135200)
    high = exp(-2*n*.025**2)+(w+t)*exp(-2*n*.005**2)+n*(69/104)**t
    print('loss and excess upper estimates',low,high)
    assert low < 2e-9 and high < 2e-11


def trial(rng,n,pulses,single):
    k = rng.binomialvariate(n,1-2**(-pulses))
    x = [n,0,0,0,0]
    for j in range(1300):
        if k:
            m = k/n
            k = rng.binomialvariate(n,.95*m if single else step(.9,m))
        if j == 1199:
            active = k/n
        if j >= 1200:
            w,d = weights(x,'vote')
            busy = rng.binomialvariate(k,.5)
            v = sample(rng,n-busy,[3*d+50*a for a in w])
            u = sample(rng,busy,[1]*5)
            x = [a+b for a,b in zip(u,v)]
    ties = x.count(max(x))
    return active, (1/ties if x[0] == max(x) else 0)


if __name__ == '__main__':
    test_bounds()
    rng = Random(71395)
    for n in (1000,10000,100000):
        for pulses,single in ((1,False),(2,False),(3,False),(3,True)):
            runs = [trial(rng,n,pulses,single) for _ in range(200)]
            print(n,pulses,single,*(round(sum(a)/len(runs),5) for a in zip(*runs)))
