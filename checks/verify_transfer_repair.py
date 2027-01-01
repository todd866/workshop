"""Expected repair-first weights. Only printed summaries use floats."""
from fractions import Fraction as Q
from math import comb
from verify_transfer_choice import trial
from verify_transfer_spread import fixation, n


def ledger(m):
    # m independent repair bills of equal size, each fluctuating by 1/m.
    prefix = [(0,0)]
    for i in range(m+1):
        mass, moment = prefix[-1]
        count = comb(m,i)
        prefix.append((mass+count, moment+(m-2*i)*count))
    assert prefix[-1] == (2**m,0)

    def weights(a,b,scale):
        def receipt(x):
            stop = min(m+1, (m*x+m*scale)//(2*scale)+1)
            mass, moment = prefix[stop]
            return mass*m*x+moment*scale

        ra,rb = receipt(a),receipt(b)
        assert 0 < rb <= ra and ra*b <= rb*a
        assert rb >= b*m*2**m
        return ra,rb
    return weights


p,v,w,margin = trial(n,256)
own = v-p
base = 2*margin
num,den = fixation(base,own,w)
print("constant repair",num/den)
for m in (1,4,16,64,256,1024):
    u,d = fixation(base,own,w,ledger(m))
    assert d < n*u and u*den < num*d
    print("repair components",m,"fixation",u/d)
for residual in (Q(1,100), Q(1,10), 1, 10):
    u,d = fixation(base+residual,own,w)
    assert u*den < num*d
    print("reduction in constant bill",float(residual),"fixation",u/d)
# Smaller variance need not increase the fixation probability.
prev = None
drops = []
for m in range(1,81):
    u,d = fixation(base,own,w,ledger(m))
    if prev is not None and prev[0]*d > u*prev[1]:
        drops.append((m-1,m,prev[0]/prev[1],u/d))
    prev = u,d
assert len(drops) == 39 and drops[0][:2] == (2,3)
print("drops",len(drops),drops[:3])
