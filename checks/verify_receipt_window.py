"""Exact channel histories, receipt policies and repair budgets."""
from fractions import Fraction as Q
from itertools import product
from verify_repair_token import run


def replay(bits,p,q,a):
    unseen, seen, paid = Q(1), Q(0), Q(0)
    for ack in bits:
        live = unseen+seen
        paid += live*(1+ack*(1-p)*a)
        seen = seen*p + live*(1-p)*(q if ack else 1)
        unseen *= p
    return unseen, paid


def best(k,p,q,a):
    v, bits = Q(0), []
    for _ in range(k):
        ack = a < (1-q)*v
        bits.insert(0,ack)
        v = 1+p*v+(1-p)*(a+q*v) if ack else 1+v
    return bits,v


for p,q,a in product([Q(0),Q(1,100),Q(1,2),Q(1)], repeat=3):
    for k in range(1,7):
        bits,v = best(k,p,q,a)
        assert replay(bits,p,q,a) == (p**k,v)
        for s in product([False,True], repeat=k):
            miss,c = replay(s,p,q,a)
            assert miss == p**k and c >= v

p = q = Q(1,100)
for k in range(2,6):
    bits,v = best(k,p,q,Q(1))
    _,_,h,slack = run(14,p**k)
    fee = Q(1,5000)
    assert (slack > fee*v*h) == (k >= 4)
    assert slack < fee*k*h
    print(k, bits, float(v),float(slack-fee*v*h),float(slack-fee*k*h))

# A common failure blocks every forward slot within the same transfer.
# Keep marginal potential forward loss at one percent.
outage = Q(1,100000)
conditional = (p-outage)/(1-outage)
assert outage+(1-outage)*conditional == p
miss = outage+(1-outage)*conditional**4
assert run(14,miss)[3] < 0
print('shared loss, residual failure',float(outage),float(miss))
