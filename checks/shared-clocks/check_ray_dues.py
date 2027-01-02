"""Exact rational pair accounting plus finite-window numerical checks."""
from fractions import Fraction as F
from itertools import product
from math import sin, cos, pi, asin
from random import Random

D=(-5,-9,3)
labels=list(product(range(3),(-1,1)))
types=[None]+labels
cost=F(1,8)

def output(a,b):
    ans=F(0)
    for j,d in enumerate(D):
        l=bool(a and a[0]==j)
        r=bool(b and b[0]==j)
        beat=(0 if l else d)-(0 if r else 2*d)
        if not beat:
            assert l and r
            ans+=F(a[1]*b[1],2)
        else:
            assert abs(beat)>=3
    return ans

def contest(x,rho):
    total=mean=avg=between=inside=0
    for a,b in product(types,repeat=2):
        i,j=int(bool(a)),int(bool(b))
        prob=(x if i else 1-x)*(x if j else 1-x)
        if i*j:
            prob*=rho*(a==b)/6+(1-rho)/36
        elif i+j:
            prob/=6
        w=F(3,2)+output(a,b)
        l,r=w-i*cost,w-j*cost
        total+=prob
        avg+=prob*(l+r)/2
        mean+=prob*(i*l+j*r)/2
        between+=prob*(F(i+j,2)-x)*(l+r)/2
        inside+=prob*(i-j)*(l-r)/4
    assert total==1
    assert inside==-x*(1-x)*cost/2
    assert between+inside==mean-x*avg==x*(1-x)*(x*rho/2-cost)
    assert (mean/avg>x)==(x*rho>F(1,4))

def windows():
    rand=Random(7782)
    for a,b in product(types,repeat=2):
        for _ in range(50):
            t=rand.uniform(64,320)
            c=0
            for j,d in enumerate(D):
                def phase(label,s):
                    if label and label[0]==j:
                        return asin(d/40)+pi*(label[1]<0),0
                    return rand.uniform(-pi,pi),s*d
                u,f=phase(a,1)
                v,g=phase(b,2)
                y,h=u-v,f-g
                c+=cos(y) if h==0 else (sin(y+h*t)-sin(y))/(h*t)
            assert abs(c/2-float(output(a,b)))<=1/64+1e-12
            assert (c/2-float(cost)*bool(a)>1/16)==bool(a and a==b)
    print("2450 settled windows passed")

if __name__=="__main__":
    for n in range(1,32):
        for k in range(33):
            contest(F(n,32),F(k,32))
    print("1023 exact contests with 49 ordered pairs each passed")
    windows()
