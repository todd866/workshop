"""Reconstruct recognition and paired growth without using the excess formula."""
from itertools import combinations, product
from fractions import Fraction as F

rank = sorted(range(8), key=lambda i: i.bit_count()%2)
def score(reverse):
    successes = 0
    for sample in combinations(rank,4):
        a,b,c,d = sample
        if not a^b^c^d:
            continue
        answers = [i.bit_count()%2 ^ reverse for i in sample]
        partial = sum(answers)!=2 or answers[0]==1
        successes += 1+2*partial
    return 37*successes

lo,hi = score(0),score(1)
assert (lo,hi)==(4440,6216)
m,d = (hi+lo)//2,(hi-lo)//2
assert lo*hi > (25*210)**2
def returns(p,c,prices):
    weights = (1-p,p)
    return sum(weights[i]*weights[j]*(prices[j]-c*(i!=j))
               for i,j in product(range(2),repeat=2))

for c in (0,1,147,148,149,150,151):
    for i in range(201):
        p = F(i,200)
        a = returns(p,c,(lo,hi))
        b = returns(p,c,(hi,lo))
        x = 4*p*(1-p)
        assert a*b-lo*hi == x*(d*d-m*c+c*c*x/4)
        assert a*b <= max(lo*hi,(m-F(c,2))**2)
        assert (a+b)/2 == m-c*x/2
        if c>0 and 0<i<200:
            assert (a+b)/2 < m
        if c==149:
            assert (a*b>lo*hi)==(22201*x>21312)
        if i in (1,100):
            print(c,p,a*b-lo*hi)

# Test the relative abundance recursion over four generations.
for seq in ((0,1,0,1),(0,0,1,1)):
    for c in (148,149,150):
        odds=F(1)
        for env in seq:
            prices=((lo,hi),(hi,lo))[env]
            odds *= returns(F(1,2),c,prices)/prices[0]
        assert odds == ((m-F(c,2))**2/(hi*lo))**2
        assert (odds>1)==(c<150)
