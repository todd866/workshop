"""Enumerate contact, port choice, slip and the ensuing two-signal decision."""
from fractions import Fraction as F
from itertools import product
from verify_relative_input import evaluate

def step(q,e,both=False,remember=False):
    assert both or not remember
    weights = [F(0)]*4
    for i,j in product(range(4),repeat=2):
        a,b=(-1)**i,(-1)**j
        mass=(q if a==b else 1-q)/8
        plus,minus=(a+b)**2//4,(a-b)**2//4
        assert plus+minus==1
        if plus or both:
            # The packet pays for the contact. A recorded minus port
            # permits inversion of both responses.
            for slip,p in enumerate((1-e,e)):
                weights[(j-i+slip+remember*minus)%4]+=mass*p
        else:
            for k in range(4):
                weights[k]+=mass/4
    assert sum(weights)==1 and weights[0]==weights[2] and weights[1]==weights[3]
    return weights

half=F(1,2)
for q,e in product((half,F(4,5),F(11,12),F(1)),(F(0),F(1,38),F(1,22),F(1,12),half)):
    for both,record in ((False,False),(True,False),(True,True)):
        w=step(q,e,both,record)
        correct=w[0]+w[2]
        expected=(1-e if record else q*(1-e)+(1-q)*e) if both else q*(1-e)+(1-q)/2
        assert correct==expected
        assert evaluate(w)==(correct,correct,1,correct)

def ledger(e,seed,rounds):
    cash=seed-F(2,5)
    q=half
    for n in range(1,rounds+1):
        if cash<5:
            return n
        w=step(q,e)
        q=w[0]+w[2]
        before=cash
        cash=cash-5+12*(q-half)
        if e==F(1,22):
            assert cash<before
            assert cash==seed-F(2,5)-10*(q-half)
    return None

assert ledger(0,F(79,10),40) is None
assert ledger(0,F(789,100),40)==3
critical=F(287,30)
assert ledger(F(1,22),critical,100) is None
for k in range(1,11):
    shortfall=F(1,10**k)
    n=ledger(F(1,22),critical-shortfall,100)
    assert F(25,6)*F(5,11)**(n-1)<shortfall<=F(25,6)*F(5,11)**(n-2)
    print('shortfall',shortfall,'first unfunded round',n)
assert ledger(F(1,20),critical,100) is not None
