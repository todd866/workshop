"""Check disk identities, a cutoff switch and delayed phase sensitivity."""
from fractions import Fraction as F
from math import fsum, log, exp, asinh
from cmath import exp as cexp

points = [(F(1),F(0)),(F(0),F(1)),(-F(3,5),F(4,5)),(-F(35,37),-F(12,37))]
assert all(x*x+y*y==1 for x,y in points)
def chord(i,j):
    return sum((x-y)**2 for x,y in zip(points[i],points[j]))
a,b,c,d = (chord(i,j) for i,j in ((0,1),(2,3),(0,3),(1,2)))
assert (a,b,c,d)==(2,F(256,185),F(144,37),F(2,5))
def compare(t):
    def cost(x): return (1-t)**2+t*x
    return cost(a)*cost(b)-cost(c)*cost(d)
for i in range(1,301):
    t = F(i,300)
    assert compare(t)==F(168,185)*t*(3-t)*(t-F(1,3))

def dist(t,x):
    return 2*asinh((float(t*x)**.5)/(1-float(t)))
t = F(1,4)
print("finite geodesic difference at t=1/4",dist(t,a)+dist(t,b)-dist(t,c)-dist(t,d))
def modes(z,w,phase=False):
    return fsum(abs(z**n-w**n*(-1 if phase and n==7 else 1))**2/n for n in range(1,2049))
worst = 0
for r in (.2,.5,.8,.95,.99):
    for k in range(1,33):
        z,w = r*cexp(1j*k),r*cexp(-.37j*k)
        q = modes(z,w)
        ref = log(1+abs(z-w)**2/((1-abs(z)**2)*(1-abs(w)**2)))
        worst = max(worst,abs(q-ref))
        assert abs(modes(z,z,True)-4*r**14/7)<1e-12
        assert abs(fsum(n*r**(2*n-2) for n in range(1,4097))*(1-r*r)**2-1)<1e-12
assert worst<1e-11
print("300 exact comparisons and 160 disk pairs passed. Max gap error",worst)
