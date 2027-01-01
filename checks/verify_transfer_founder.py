"""Conditional survival bounds over every common 12-transition history."""
from fractions import Fraction as Q
from itertools import product

scale = 10**18


def branch(u,v,rate,up):
    # Each slot has probability x/2 of leaving a surviving branch.
    d = 4000*rate.denominator*scale
    a = rate.numerator*(1729*u+271*v)
    assert 0<=a<=d
    return (scale*a*(2*d-a)+(d*d-1 if up else 0))//(d*d)


def history(path,rates):
    # Forward expected counts, initially one founder of unknown fair class.
    a = b = Q(1,2)
    total = 0
    for flip in path:
        total += 1/(a+b)
        x,y = a*rates[0],b*rates[1]
        a,b = (1729*x+271*y)/2000,(271*x+1729*y)/2000
        if flip:
            a,b = b,a
    lower = 1/(1/(a+b)+Q(9,2)*total)
    upper = 1/(1/(a+b)+total/4)
    # Backward survival with outward rounding and the same flips for all.
    def backward(up):
        u = v = scale
        for flip in reversed(path):
            if flip:
                u,v = v,u
            u,v = branch(u,v,rates[0],up),branch(v,u,rates[1],up)
        return Q(u+v,2*scale)
    lo,hi = backward(False),backward(True)
    assert lower<=lo<=hi<=upper
    return lo,hi


def check():
    n = 12
    for power in (1,3):
        factor = Q(999,1000)**power/(1+Q(12,1000)*Q(729,1000))
        rates = Q(8,7)*factor,Q(6,7)*factor
        low = high = Q(0)
        for path in product((0,1),repeat=n):
            lo,hi = history(path,rates)
            weight = Q(3**(n-sum(path)),4**n)
            low += lo*weight
            high += hi*weight
        assert high-low<Q(1,10**15)
        print(power,float(low),float(high))


if __name__ == "__main__":
    check()
