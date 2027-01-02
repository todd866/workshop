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

def contest(t,h):
    p=[Q(1,4)]*4
    # Periodic rational test response, distinct lags per type.
    w=[]
    for e,lag in zip([2,3,4,5],[0,1,2,3]):
        z=(e*t/h+Q(lag,7))%1
        w.append((24//e)*max(0,1-min(z,1-z)-Q(1,e)))
    for _ in range(8):
        q=[a*b for a,b in zip(p,w)]
        assert sum(q)>0
        new=[]
        for i,x in enumerate(q):
            start=2*(i//2)
            group=slice(start,start+2)
            new.append((x+sum(q[group])*p[i]/sum(p[group]))/(2*sum(q)))
        p=new
        assert sum(p)==1
    return p

for c in (Q(1,31),Q(7,5),Q(101)):
    assert contest(c,3*c)==contest(Q(1),Q(3))
assert contest(Q(1),Q(3))!=contest(Q(1),Q(6))
print("four readings, rescalings and fixed-time control passed")
