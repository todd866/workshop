"""Exact integer phase checks. The scale grows by four per iterate."""
from fractions import Fraction as F
from math import gcd


def wrap(z, scale):
    half = 105*scale//2
    return (z+half) % (2*half)-half


def check():
    c = [-44,-16,16,44]
    trials = 0
    for i in range(4):
        for e in range(-12,13):
            for f in range(-12,13):
                if 4*e*e+4*f*f-7*e*f >= 640:
                    continue
                s = 4
                x,y = c[i]*s+e,c[(i+1)%4]*s+f
                for j in range(64):
                    assert (x>0)==(c[(i+j)%4]>0)
                    z = wrap(7*y-4*x,4*s)
                    assert wrap(7*y-z,4*s)==4*x
                    x,y,s = 4*y,z,4*s
                trials += 1
    count = 0
    for m in range(2,101):
        for p in range(1,m):
            if gcd(p,m)!=1:
                continue
            for offset in (0,1):
                signs = [(offset+2*i*p)%(2*m)<m for i in range(m)]
                flips = [v!=signs[i-1] for i,v in enumerate(signs)]
                reject = all(flips) or any(not v and not flips[i-1]
                                           for i,v in enumerate(flips))
                reject |= any(v and flips[i-1] and not flips[i-2]
                              for i,v in enumerate(flips))
                assert reject == (m!=4)
                count += 1
    d, cost = F(9,10), F(69,100)
    tail = 20-2*cost*d/(1-d*d)
    bound = -5*(1+d+d**3)+7*d*d-cost*(1+d*d+d**3)+d**4*tail
    assert bound < -F(39,100)
    print(trials, "seeds x 64 steps,", count, "free orbits, bound", bound)


if __name__ == "__main__":
    check()
