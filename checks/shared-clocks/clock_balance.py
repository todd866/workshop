"""Exact spline check. Strip common TT factor and normalize the base signal to -1."""
from fractions import Fraction as Q
from math import comb,factorial
from functools import lru_cache
# y = 48 t. Twelve equal boxes half-width 2, m more half-width 1.
@lru_cache(None)
def piece(m,deriv,n):
    p=11+m-deriv
    scale=Q(48**(deriv+1),4**12*2**m*factorial(p))
    return [scale*comb(p,k)*sum((-1)**(i+j)*comb(12,i)*comb(m,j)*v**(p-k)
            for i in range(13) for j in range(m+1) if (v:=n+24+m-4*i-2*j)>=0)
            for k in range(p+1)]
@lru_cache(None)
def pair(m,a,l,b):
    area=moment=0
    for n in range(-29,29):
        A,B=piece(m,a,n),piece(l,b,n)
        coeff=[Q(0)]*(len(A)+len(B)-1)
        for i,v in enumerate(A):
            for j,w in enumerate(B):
                coeff[i+j]+=v*w
        val=sum(c/(i+1) for i,c in enumerate(coeff))
        area+=val
        moment+=n*val+sum(c/(i+2) for i,c in enumerate(coeff))
    return area/48,moment/(48*48)

# Cross action, and forces at A,B centred at 3,2 for the signal.
norm=pair(3,5,3,5)[0]
assert norm>0 and pair(3,5,3,6)==(0,-norm/2)
ia,ma=pair(1,0,5,11)
assert ia==0 and pair(1,5,5,5)[0]==norm
A,B=-ma/norm,Q(-1,2)
print("signal first moments / |action|",float(A),float(B))
# For even correction pulses, checked independently on both sides.
p,q=pair(3,0,3,6)
assert p<0 and q==0 and pair(1,0,5,6)==(p,0)
assert pair(3,0,3,5)[0]==0 and pair(1,0,5,5)[0]==0
# Solve for actual drive multipliers, then recompute all moments.
z=-(A+B)/2
y=(A-74*z)/40
x=-y-z
totalA=totalB=0
for t,s,j in [(40,1,x),(80,1,y),(120,-1,z)]:
    amp=j*norm/(s*p)
    iA,mA=pair(1,0,5,6)
    iB,mB=pair(3,0,3,6)
    totalA-=s*amp*iA
    totalB+=s*amp*iB
    A-=s*amp*((t+s*3)*iA+mA)/norm
    B+=s*amp*((t+s*2)*iB+mB)/norm
    print("centre, orientation, B impulse / |action|",t,s,float(j))
assert totalA==totalB==A==B==0
print("final mixed impulses and first moments", totalA,totalB,A,B)
