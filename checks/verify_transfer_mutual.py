"""Exact mutual repair settlement under exchangeable signed shocks."""
from fractions import Fraction as Q
from math import comb
from verify_transfer_choice import trial
from verify_transfer_spread import fixation, n

p,v,w,margin = trial(n,256)
own,base = v-p,2*margin
law = [(57,Q(115,116)), (115,Q(1,116))]
assert sum(prob*j/n for j,prob in law) == Q(1,2)
assert sum(prob*j*(j-1)/(n*(n-1)) for j,prob in law) == Q(1,4)
assert sum(prob*(2*j-n)**3 for j,prob in law) == n*(n-1)
assert sum(prob*comb(j,3)/comb(n,3) for j,prob in law) == (1+Q(1,113))/8

for k in range(n+1):
    total = n*base+Q(k,n)*(own+(n-1)*w)
    assert 1 < total < 3
    for j in range(n+1):
        shock = 2*j-n
        assert (total+shock >= 0) == (shock >= -1)
        if shock >= -1:
            assert (shock+1)*(n-shock) >= 0
            assert ((shock+1)*(n-shock) == 0) == (j in (57,n))
    for j,prob in law:
        assert total+2*j-n > 0
        # A single uniformly chosen sign flips.
        assert (total+2*j-n-2 < 0) == (j == 57)
print("independent failure",sum(comb(n,j) for j in range(57))/2**n,
      "one flip",float(law[0][1]*57/n))


def settled(a,b,scale,k):
    t = k*a+(n-k)*b
    assert n*a > n*b > scale
    assert scale < t < 3*scale

    def weight(x):
        return n*(n*x-scale)*(t+n*scale)+(n*x+n*scale)*(t-scale)

    ca,rb = weight(a),weight(b)
    assert ca*b > rb*a > 0
    assert k*ca+(n-k)*rb == n*(n+1)*(t-scale)*(t+n*scale)
    return ca,rb


u,d = fixation(base,own,w)
x,y = fixation(base,own,w,settled=settled)
assert x*d > u*y
print("expected weights",u/d,"sample after repair",x/y)
