"""Direct two-state transition matrices for a reused, noisy register."""
from fractions import Fraction as F
from itertools import product

def weights(bit,p):
    return p if bit else 1-p

def row(old,b,r):
    trans = [0,0]
    mistakes = heat = 0
    for slip,swap,bath in product((0,1), repeat=3):
        p = weights(slip,F(1,22))*weights(swap,r)*weights(bath,F(1,1+2**b))
        residual = old ^ slip
        new = bath if swap else residual
        outgoing = residual if swap else bath
        assert residual+bath == new+outgoing
        trans[new] += p
        mistakes += p*residual
        heat += p*b*(outgoing-bath)
    assert sum(trans)==1
    return trans,mistakes,heat

def score(b,r):
    a,c = row(0,b,r),row(1,b,r)
    x = a[0][1]/(a[0][1]+c[0][0])
    assert (1-x)*a[0][1]+x*c[0][1]==x
    error = (1-x)*a[1]+x*c[1]
    heat = (1-x)*a[2]+x*c[2]
    assert heat == b*(error-x)
    net = 1-12*error-heat
    assert 2*(1+10*r)*(1+2**b)*(net+5)==r*(120-b)*(2**b-1)
    return net

for r in (F(0),F(1,2),F(7,8),F(1290,1451),F(15,16),F(1)):
    scores=[score(b,r) for b in range(130)]
    assert (max(scores)>0)==(r>F(1290,1451))
    assert r==0 or [i for i,g in enumerate(scores) if g==max(scores)]==[7]
    print('refresh',r,'best surplus',max(scores),float(max(scores)))

# Four and three fresh half-swaps, with heat measured on every outgoing bit.
for n in (3,4):
    for old in (0,1):
        p=F(old)
        heat=0
        for _ in range(n):
            q=(p+F(1,129))/2
            heat+=7*(p-q)
            p=q
        assert p==F(old,2**n)+(1-F(1,2**n))*F(1,129)
        assert heat==7*(old-p)
