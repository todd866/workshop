"""Two unknown signs on fresh inputs. Exhaust every four-tick phase labelling."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product

signs = (-1,1)
def pulse(a,b,d,c):
    return (c+a+d,c+b-d,c-a+d,c-b-d)

def run(s,samples):
    x,y,z=s
    for kick in samples:
        x,y,z=kick-y,x,kick-z
    return x,y,z

def trained(a,b,d):
    s=(0,0,0)
    for n in range(1,9):
        s=run(s,pulse(a,b,d,n))
        assert s==(-2*n*b,-2*n*a,-4*n*d)
        assert run(s,(0,)*4)==s
    return s

for a,b,d in product(signs,repeat=3):
    x,y,z=trained(a,b,d)
    for u,v in product(signs,repeat=2):
        assert (-y*(a*u)>0)==(u>0)
        assert (-z*(d*v)>0)==(v>0)

# The decoder sees the entire rotated block and both fresh encoded bits.
# Each history records the correct action for each task separately.
cases=[]
for a,b,d,u,v in product(signs,repeat=5):
    seq=pulse(a,b,d,0)
    for k in range(4):
        cases.append((k,(seq[k:]+seq[:k],a*u,d*v),(u,v)))

def scores(labels):
    data=defaultdict(lambda:[Counter(),Counter()])
    for k,obs,truth in cases:
        for j,t in enumerate(truth):
            data[labels[k],obs][j][t]+=1
    return tuple(F(sum(max(q[j].values()) for q in data.values()),len(cases))
                 for j in range(2))

def partitions(p=(0,)):
    if len(p)==4:
        yield p
    else:
        for x in range(max(p)+2):
            yield from partitions(p+(x,))

assert scores((0,1,0,1))==(F(1,2),1)
assert scores((0,1,0,2))==(F(3,4),1)
for k in range(1,5):
    records={p:scores(p) for p in partitions() if max(p)+1==k}
    assert len(records)==(1,7,6,1)[k-1]
    assert max(map(sum,records.values()))==(1,F(3,2),F(7,4),2)[k-1]
    if k==3:
        assert set(records.values())=={(F(3,4),1),(F(7,8),F(3,4))}
    best=max(6*(sum(pair)-1) for pair in records.values())
    both=any(all(6*(s-F(1,2))>F(11,5) for s in pair) for pair in records.values())
    assert both==(k==4)
    assert (best>F(22,5))==(k>=3)
    print(k,len(records),best,both)
