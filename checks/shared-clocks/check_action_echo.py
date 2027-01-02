"""Independent numerical checks, standard library only."""
from math import sqrt, pi
from cmath import exp
from fractions import Fraction as Q

def levels(s):
    return [sqrt((1.05+k*s)**2-1) for k in (22,11,9,0)]

def gap(s):
    a,b,c,d = levels(s)
    return a+d-b-c

lo,hi = .001,.004
assert gap(lo)>0>gap(hi)
for _ in range(48):
    mid=(lo+hi)/2
    if gap(mid)>0:
        lo=mid
    else:
        hi=mid
s=(lo+hi)/2
assert abs(gap(s))<1e-14
w=[1-x for x in levels(s)]
assert 0<w[0]<w[1]<w[2]<w[3]<1
m=[x-x*x/2 for x in w]
v=[2*(sqrt(1-x)-sqrt(.5)) for x in m]
assert max(abs(x+y*sqrt(1-x)-y*y/4-.5) for x,y in zip(m,v))<1e-14
tick=pi/(2*sqrt(2)*s)
rows=[[exp(1j*(x-v[0])*k*tick)/2 for x in v] for k in range(4)]
for i,(a,b,c,d) in enumerate(rows):
    assert abs(2*abs(a*d-b*c)-i%2)<1e-11
    for j,row in enumerate(rows):
        assert abs(sum(x.conjugate()*y for x,y in zip(rows[i],row))-(i==j))<1e-11
print("s, tick in units of action/r",s,tick)

from math import log
D=[2*sqrt(1-x)*(1+2*x*log((2-2*x)/(1-2*x))) for x in m]
a,b,c=[y-x for x,y in zip(D,D[1:])]
q=(2*a+3*b+2*c)/3
assert 0<min(a,b,c) and max(a+b,b+c)<q<a+b+c
limit=(D[-1]+q)/tick

def gram(width):
    # Direct integration of translated rectangular amplitudes.
    ends=sorted(D+[x+width for x in D])
    out=[[0.]*4 for _ in D]
    for l,r in zip(ends,ends[1:]):
        active=[i for i,x in enumerate(D) if x<(l+r)/2<x+width]
        for i in active:
            for j in active:
                out[i][j]+=(r-l)/width
    return out

def witness(width):
    g=gram(width)
    row=rows[1]
    return sum(abs(x*y)**2*g[i][j] for i,x in enumerate(row)
               for j,y in enumerate(row))

for k in range(1,2001):
    width=k*q/1000
    f=witness(width)
    if k==1000:
        assert abs(f-.5)<1e-12
    else:
        assert (f>.5)==(width>q)
assert abs(witness(min(a,b,c)/2)-.25)<1e-12
for r in (.125,1.,3.,100.):
    for ratio in (.99,1.01):
        H=ratio*limit*r*r
        wmax=tick*H/r**2-D[-1]
        assert (witness(wmax)>.5)==(ratio>1)
print("delays", D, "threshold width",q, "critical H/r^2",limit)
print("2000 pulse widths and 8 rescaled deadlines passed")
