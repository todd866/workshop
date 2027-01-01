"""Exact changes of exchangeable count laws. Supplies are never edited in place."""
from fractions import Fraction as Q
from math import comb


def volume(a,b,c):
    return (b-a)*(c-a)*(c-b)


def run(law, reverse=False, adjacent=False):
    p = law.copy()
    n = len(p)-1
    # Two credits meet a total deviation of -1 but not -3.
    floor = next(j for j in range(n+1) if 2+2*j-n >= 0)
    last = None
    steps = 0
    while True:
        assert min(p) >= 0 and sum(p) == 1
        moment = [sum(x*(2*j-n)**r for j,x in enumerate(p)) for r in (1,2,3)]
        assert moment[:2] == [0,n]
        risk = sum(p[:floor])
        debt = sum(p[j]*(n-2*j-2) for j in range(floor))
        if last:
            assert risk < last[0] and debt < last[1] and moment[2] > last[2]
        last = risk,debt,moment[2]
        if not risk:
            assert p[floor] == Q(n,n+1) and p[-1] == Q(1,n+1)
            assert steps <= n-2
            return steps,risk
        low = [j for j in range(floor) if p[j]]
        high = [j for j in range(floor+1,n) if p[j]]
        assert high
        a,b,c = low[-1 if reverse else 0],floor,high[0]
        d = c+1
        if adjacent and d-a > 3:
            return steps,risk
        da,db,dc,dd = volume(b,c,d),volume(a,c,d),volume(a,b,d),volume(a,b,c)
        size = min(p[a]/da,p[c]/dc)
        for index,delta in ((a,-da),(b,db),(c,-dc),(d,dd)):
            p[index] += size*delta
        steps += 1


for n in range(3,116,2):
    iid = [Q(comb(n,j),2**n) for j in range(n+1)]
    for reverse in (True,False):
        steps,risk = run(iid,reverse)
        if n == 115:
            print("independent",reverse,steps,risk)
trap = [Q(0)]*116
trap[55],trap[69] = Q(23,28),Q(5,28)
assert run(trap,adjacent=True) == (0,Q(23,28))
print("two-point law",run(trap))
print("114 independent starts and two sparse cases passed")
flipped = [Q(0)]*116
flipped[56],flipped[58],flipped[114] = Q(57,116),Q(58,116),Q(1,116)
print("after one flipped sign",run(flipped))
assert 2**115 % 116 != 0
