"""Bracket the first profitable courtship generation without rounded decisions."""
from fractions import Fraction as F

def cutoff(novel):
    g = F(5,16)*novel
    return g/(1-g+g*F(125,148))

def run(novel, cost, scale=10**28):
    # Propagate population shares directly using gross and net receipts.
    # The increasing odds map proved in Lean implies increasing share updates.
    g = F(5,16)*novel
    low = high = scale//100
    def update(k):
        p = F(k,scale)
        mean = 1-g+p*g
        flexible = p*(1/mean-cost)
        other = (1-p)*(1-g)/mean
        assert flexible+other==1-cost*p
        return scale*flexible/(flexible+other)
    for n in range(10001):
        if 148*low > 125*scale:
            return n
        assert 148*high <= 125*scale
        lower,upper=update(low),update(high)
        low=lower.numerator//lower.denominator
        high=-(-upper.numerator//upper.denominator)
        assert 0<=low<=high<=scale
    raise AssertionError('no crossing certified')

assert cutoff(1)==F(740,2253)
for z in [F(1,4),F(1,2),F(1)]:
    for cost in [F(1,10),F(1,5),F(3,10),F(8,25),F(33,100)]:
        if cost>=cutoff(z):
            # At or below the target share, its upper edge maps inward.
            p=F(125,148)
            m=1-F(5,16)*z*(1-p)
            assert p*(1/m-cost)/(1-cost*p)<=p
            print(z,cost,'excluded')
        else:
            n=run(z,cost)
            assert n==run(z,cost,10**35)
            print(z,cost,n)
