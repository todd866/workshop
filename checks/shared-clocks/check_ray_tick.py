"""Exact checks for the local counter and schedule assumptions, Python 3."""
from fractions import Fraction as F
from random import Random
from math import floor

speeds=(101,211,103,217,106,219)
M=3000000
fraction=F(11000,M)
offsets=(-2,-1,1,2)

def distance(x):
    return abs(x-round(x))

def margin(v):
    n=len(v)
    return min(distance(F(k*v[(i+h)%n],v[i]))
               for i in range(n) for h in offsets for k in range(1,5))

def run(v,phases,count):
    # In units with period 1/v. Include simultaneous raw ticks.
    n=len(v)
    minimum=count
    total=0
    for i,a in enumerate(v):
        good=[]
        for k in range(1,count+1):
            t=(k-phases[i])/a
            if t*a<fraction:
                continue
            blocked=False
            for h in offsets:
                j=(i+h)%n
                y=t*v[j]+phases[j]
                if floor(y)>=1 and y-floor(y)<=fraction*F(v[j],a):
                    blocked=True
            good.append(int(not blocked))
        minimum=min(minimum,min(sum(good[j:j+5]) for j in range(len(good)-4)))
        total+=sum(good)
    return minimum,total

def ancestry():
    for r in (F(2,3),F(1,5)):
        a=2*r/(1+r*r)
        for n in (10,12,18,24):
            c=[(r**k+r**(n-k))/(1+r**n) for k in range(n+1)]
            for i in range(n):
                for j in range(n):
                    if i==j:
                        continue
                    k=(i-j)%n
                    assert a*(c[k-1]+c[k+1])/2==c[k]
            m=1-a
            s=F(1,200000)
            e=6*s/m+F(1,10000)
            if r==F(2,3):
                assert s/m*(F(1,960)-e)>F(3,10**8)
            else:
                assert s/m*(-F(1,256)+e)<-F(2,10**8)

def main():
    assert margin(speeds)==F(2,219)>F(1,120)>fraction*F(11,5)
    rng=Random(234)
    total=0
    for n in (12,18,24):
        v=speeds*(n//6)
        for trial in range(8):
            phases=[F(rng.randrange(10**6),10**6) if trial else F(0) for _ in v]
            minimum,events=run(v,phases,200)
            assert minimum>=1
            total+=events
    print("86400 raw slots,",total,"admitted")
    v=(101,211)*6
    assert run(v,[F(0)]*12,200)==(0,0)
    ancestry()
    print("starvation control, neutral pair updates and margins passed")
if __name__=="__main__":
    main()
