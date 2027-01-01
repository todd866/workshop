"""Exact nuisance cancellations for the four distances in CLOCK_RADIATION.md."""
from fractions import Fraction as Q
from math import comb
radii=[Q(i,10) for i in (1,3,5,8)]
def moment(m,r):
    # Lens at L=2r, common π A³ removed. u=3.8-x.
    return sum(c*comb(m,j)*Q(19,5)**(m-j)*(-1)**j*(1-r**(j+d+1))/(j+d+1)
          for d,c in [(3,Q(4,3)),(2,-2*r),(0,Q(2,3)*r**3)]
          for j in range(m+1))
v=[moment(3,r) for r in radii]
g=[moment(4,r) for r in radii]
def weight(i):
    j,k,l=[(i+a)%4 for a in range(1,4)]
    return (-1)**i*((v[k]-v[j])*(g[l]-g[j])-(v[l]-v[j])*(g[k]-g[j]))
w=list(map(weight,range(4)))
s=sum(map(abs,w))
print([str(x/s) for x in w])
print([float(x/s) for x in w])
assert s>0 and sum(w)==sum(x*y for x,y in zip(w,v))==sum(x*y for x,y in zip(w,g))==0
print("All three exact cancellations passed.")
