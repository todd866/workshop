"""Exact mode equations and numerical propagation, Python 3."""
from fractions import Fraction as F
from cmath import exp
from math import isclose

def equation(r,k,sign,law):
    p,a,b,h = law
    s=r*r
    f=(1-s)*r**k
    v=k*(r**(k-1))-(k+2)*r**(k+1)
    acc=k*(k-1)*r**(k-2)-(k+2)*(k+1)*r**k
    w=k+2
    return acc+p*v/r+(a*w*w+2*h*sign*w*k/s-b*k*k/s)*f/(1-s)

checks=0
for i in range(1,25):
    r=F(i,25)
    s=r*r
    for j in range(-4,5):
        q=F(j,8)
        law=(1+2*q,1+q,1-q,-(1+s)*q/2)
        assert s*law[1]*law[2]+law[3]**2==s+(1-s)**2*q*q/4
        for k in range(21):
            assert equation(r,k,1,law)==0
            assert equation(r,k,-1,law)==2*(1+s)*q*k*(k+2)*r**(k-2)
            checks+=2

worst=0
for k in range(64):
    time=k*.13
    angle=k*.21
    for sign in (1,-1):
        z=.97*exp(1j*(sign*angle-time))
        for r in (.1,.5,.9,.99):
            bulk=sum((n+1)*z**n*(1-r*r)*r**n for n in range(1024))
            exact=(1-r*r)/(1-r*z)**2
            worst=max(worst,abs(bulk-exact))
            assert isclose(abs(exp(-2j*time)),1)
assert worst<1e-10
print(checks,"exact mode tests, 512 series checks, maximum absolute error",worst)
