"""Independent finite check of mismatched displays and teaching."""
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter

cube = range(8)
rules = list(product((-1,1),repeat=8))
affine = [tuple(sign*(-1)**((s&i).bit_count()) for i in cube)
          for sign in (1,-1) for s in cube]

def agreement(r, sender, chooser):
    # Signed integer numerator in units of 1/8000 for error r/10.
    return sum(sender[j]*chooser[i]*r**d*(10-r)**(3-d)
               for i in cube for j in cube for d in [(i^j).bit_count()])

def gap(sender,chooser):
    return F(agreement(1,sender,chooser)-agreement(2,sender,chooser),8000)

for i,rule in enumerate(affine[:8]):
    for j,other in enumerate(affine[:8]):
        if i!=j:
            assert agreement(1,rule,other)==agreement(2,rule,other)==0
    assert max(agreement(1,f,rule) for f in rules)==agreement(1,rule,rule)
    assert max(gap(rule,g) for g in rules)==gap(rule,rule)

old,new=affine[1],affine[7]
G,H=gap(old,old),gap(new,new)
assert (G,H)==(F(1,5),F(37,125))
for target in affine:
    outcomes=Counter()
    for sample in combinations(cube,4):
        compatible=[f for f in affine if all(f[i]==target[i] for i in sample)]
        outcomes[len(compatible)]+=1
        if len(compatible)==1:
            assert compatible[0]==target
    assert outcomes=={1:56,2:14}

# Ambiguous examples leave the old display unchanged.
def expected(pool,chooser):
    results=[]
    for sample in pool:
        match=[f for f in affine if all(f[i]==chooser[i] for i in sample)]
        results.append(gap(match[0] if len(match)==1 else old,chooser))
    return sum(results)/len(results)

without=expected(combinations(cube,4),new)
repeat=expected(product(cube,repeat=4),new)
assert without-G==F(23,625) and G/without==F(125,148)
assert repeat==H*F(56*24,8**4)<G
print('incumbent, distinct, replacement',G,without,repeat)
