"""Exact checks of all feasible actions and endpoints of the cost intervals."""
from fractions import Fraction as F
from itertools import product

states=list(product(range(-1,2),repeat=3))
critical=F(25,29)

def key(x):
    return min(a[i:]+a[:i] for a in (x,tuple(-v for v in x[::-1])) for i in range(3))

bias=dict(zip(sorted(set(map(key,states))),[-39,-25,-25,-12,-15,-21,0]))

def h(x,c):
    if c==critical:
        return F(bias[key(x)],29)
    if c==0:
        return -F(sum(map(abs,x)),3)
    assert c==2
    return F(0)

def actions(x,i):
    j=(i+1)%3
    for a,b in product(range(2),repeat=2):
        y=list(x)
        y[i]+=a
        y[j]-=b
        if y[i]<=1 and y[j]>=-1:
            yield tuple(y),a+b

def check():
    total=0
    for c,opt in [(0,F(4,3)),(critical,F(18,29)),(2,F(0))]:
        for x in states:
            best=0
            for i in range(3):
                moves=list(actions(x,i))
                avail=max(a for y,a in moves)
                scores=[(a-(c if a else 0)+h(y,c)-h(x,c),a) for y,a in moves]
                top=max(scores)[0]
                best+=top
                for v,a in scores:
                    total+=1
                    if c==0:
                        assert top-v >= F(2,3)*(avail-a)
                    if c<=critical and a==avail:
                        assert v==top
                    if c>=critical and sum(x)==0 and a==(2 if avail==2 else 0):
                        assert v==top
                    if c==2 and a==1:
                        assert top-v==1
            assert best==3*opt,(c,x,best)
    return total

def forced_word(x,k):
    counts=[0]*3
    for i in [0,1]*k:
        y,a=max(actions(x,i),key=lambda item:item[1])
        for j in range(3):
            counts[j]+=int(x[j]!=0 and y[j]==0)
        x=y
    assert counts[1]>=k-1 and max(counts[0],counts[2])<=1

if __name__=='__main__':
    print(check(),'state/contact/action/price checks')
    for x in states:
        for k in range(1,21):
            forced_word(x,k)
    print('540 asymmetric contact runs passed')
