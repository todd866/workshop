"""Optimal decisions from two whole records under unknown timing offsets."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from verify_resonant_input import signs, pulse, run

def observe(a,b,d,k):
    f=pulse(a,b,d,0)
    return f[k:]+f[:k]

def invariant(x,y,z):
    return -x*y*z//16

def evaluate(weights,shared=True):
    data=defaultdict(Counter)
    for a,b,d,u,v in product(signs,repeat=5):
        for other in ((b,) if shared else signs):
            for k,j in product(range(4),repeat=2):
                if not weights[j]:
                    continue
                ref=observe(a,b,d,k)
                msg=observe(a*u,other,d*v,(k+j)%4)
                x,y,z=run((0,0,0),ref)
                X,Y,Z=run((0,0,0),msg)
                assert invariant(x,y,z)*invariant(X,Y,Z)==u*v*b*other
                if j%2==0 and shared:
                    assert (1 if (z*Z>0) else -1)==v
                    assert (1 if abs(x*X+y*Y)==8 else -1)==u
                data[ref,msg][u,v]+=weights[j]
    def accuracy(target):
        correct=total=0
        for outcomes in data.values():
            counts=Counter()
            for (u,v),mass in outcomes.items():
                counts[target(u,v)]+=mass
                total+=mass
            correct+=max(counts.values())
        return F(correct,total)
    return tuple(map(accuracy,(lambda u,v:u,lambda u,v:v,lambda u,v:u*v,lambda u,v:(u,v))))

half=F(1,2)
assert evaluate((1,0,0,0))==(1,1,1,1)
assert evaluate((1,0,1,0))==(1,1,1,1)
assert evaluate((1,1,1,1))==(half,half,1,half)
assert evaluate((1,1,1,1),False)==(half,half,half,F(1,4))
assert evaluate((2,1,0,1))==(F(5,8),F(5,8),1,F(5,8))
for odd in range(31):
    even=30-odd
    p=F(max(even,odd),30)
    assert evaluate((even,odd,even,odd))==(p,p,1,p)
    assert (6*(p-half)>F(11,5))==(min(even,odd)<4)
print("Two records checked, including 31 symmetric delay laws")

# Keep the pilot and payload aligned with each other, with a separate reference.
for a,b,d,u,v,w in product(signs,repeat=6):
    for i,j in product(range(4),repeat=2):
        ref = run((0,0,0),observe(a,b,d,i))
        pilot = run((0,0,0),observe(a*w,b,d,j))
        msg = run((0,0,0),observe(a*u,b,d*v,j))
        second = pilot[2]*msg[2]//16
        first = invariant(*ref)*invariant(*msg)*second
        assert (first,second)==(u,v)
print('1024 pilot cases passed')
