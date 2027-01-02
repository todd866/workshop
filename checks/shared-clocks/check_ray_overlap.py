"""Check local gates, finite event paths and scalar margins. Python 3."""
from fractions import Fraction as Q
from itertools import product
from random import Random
from math import pi

def gates():
    for n in range(3,9):
        for sites in product(range(4),repeat=n):
            balance=one=0
            for i,u in enumerate(sites):
                for v in (sites[i-1],sites[(i+1)%n]):
                    dx=(u%2)-(v%2)
                    balance+=(u//2)*(v//2)*dx
                    one+=(u//2)*dx
            assert balance==0
            if sites==(3,0,0):
                assert one==2
    print("87360 binary/ready rings. One-sided counterexample checked.")

def paths(n,rate,seed):
    # Stress the dead-time accounting at elevated rates. Labels are synthetic.
    rng=Random(seed)
    last=[0.]*n
    speed=[(1+(i%2)*1.1+rng.random()*.1) for i in range(n)]
    row=[rng.randrange(3) for i in range(n)]
    rates=(5,9,3)
    def span(i):
        return 444*2*pi/(speed[i]*rates[(row[i]+1)%3])
    now=busy=0.
    blocked=[0,0]
    for tick in range(10000):
        gap=rng.expovariate(n*rate)
        busy+=sum(min(gap,max(0.,t+940-now)) for t in last)
        now+=gap
        i=rng.randrange(n)
        j=(i+rng.choice((-1,1)))%n
        h=(i+rng.choice((-1,1)))%n
        assert span(i)<940
        mode=rng.randrange(3)
        if mode==1 and (now-last[i]<span(i) or now-last[j]<span(j)):
            assert min(now-last[i],now-last[j])<=940
            blocked[0]+=1
            continue
        if mode==2 and (now-last[i]<span(i) or now-last[h]<span(i)):
            assert min(now-last[i],now-last[h])<=940
            blocked[1]+=1
            continue
        if mode==2 and rng.random()<.5:
            continue
        row[j]=row[i] if mode else rng.randrange(3)
        last[j]=now
    assert busy<=940*(n+10000)
    assert min(blocked)>0
    print(n,rate,blocked)

def margins():
    s=Q(1,200000)
    z=940*(1+s)/10**9
    assert z<Q(1,10**6)
    b=13*(s+2*z)
    err=6*b+2*z+Q(1,10000)
    assert err<Q(648,10**6)
    assert 13*s*(Q(1,960)-err)>Q(25,10**9)
    assert 13*s*(Q(1,256)-err)/8>Q(25,10**9)

if __name__=="__main__":
    gates()
    margins()
    for n in (10,32):
        for rate in (1e-4,1e-2):
            paths(n,rate,n)
