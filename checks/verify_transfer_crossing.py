"""Finite supply bounds and a positive path in the divisible population."""
from fractions import Fraction as Q

s,a,u = Q(1,7),Q(12,1000),Q(1,2000)
R = (1+s)*(1+a)/(1-s)
N,T = 10**6,200


def passage(H):
    # Upper envelope of expected counts of still unhit ancestral paths.
    # The lower endpoint reflects an attempted negative move into a stay.
    mass = [Q(N)]+[Q(0)]*(H-1)
    hits = Q(0)
    for _ in range(T):
        hits += R*u*mass[-1]
        mass = [R*((1-2*u)*v+u*mass[max(0,i-1)]+
                   (u*mass[i+1] if i+1<H else 0)) for i,v in enumerate(mass)]
    return hits


def check():
    step = Q(9,1000)
    for i in range(1,34):
        q = i*step
        mean = q*s/2/(1-q*(1-s*s)/2)
        assert s*mean<a*q
    assert 33*step<Q(3,10)<34*step
    assert 81*step==Q(729,1000)
    assert (1+a*81*step)/(1-2*u)<Q(101,100)
    seed = (u*(1-s)/(1+a))**81
    assert seed>0
    print("seed lower bound",float(seed))
    for H,t in ((34,400),(81,1000)):
        factor = R*(1+u*(t-1))
        bound = N*sum(factor**i for i in range(1,T+1))/t**H
        hit = passage(H)
        assert 0<hit<=bound<Q(1,10**38)
        print("level, first passage bound, moment bound",H,float(hit),float(bound))


if __name__ == "__main__":
    check()
