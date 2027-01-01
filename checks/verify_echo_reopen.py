"""Opportunity, inheritance and changing dependence at fixed pair marginals."""
from itertools import product
from fractions import Fraction as Q
from math import lcm


def events(t):
    # E is the local error, U the upstream occupancy. Both have mean 1/4.
    for hit, error, flag in product((0,1), repeat=3):
        mass = (t if error and flag else Q(1,4)-t if error or flag else Q(1,2)+t)
        yield (hit, hit ^ error, flag), mass/2


def table(i):
    return tuple((i >> (x+2*(u & (i >> 4)))) & 1
                 for x,u in product((0,1), repeat=2))


def payoff(t, rule):
    return sum(p*(24-Q(1+x+u,4)-
                  10*((1-h)+int(rule[2*x+u] != h)))
               for (h,x,u),p in events(t))


def witness(t, den, target, floor):
    pay = [payoff(t,table(i)) for i in range(32)]
    scale = lcm(*(p.denominator for p in pay))
    w = [int(p*scale) for p in pay]
    assert min(w)>0
    # Pull a signed share test back through the unnormalised update.
    v = [floor.denominator*int(target(i))-floor.numerator for i in range(32)]
    for n in range(1,501):
        v = [w[i]*((den-5)*x+v[i^1]+v[i^2]+v[i^4]+v[i^8]+v[i^16])
             for i,x in enumerate(v)]
        if min(v) > 0:
            print(t, target.__name__, floor, n)
            return n
    raise AssertionError("no uniform bound by 500 generations")



def opened(i):
    return i >= 16


def closed(i):
    return not opened(i)


def parity(i):
    return table(i) == (0,1,1,0)


def other(i):
    return not parity(i)


def pairs(t):
    return [sum(p for e,p in events(t) if (e[j],e[k]) == (a,b))
            for j,k in ((0,1),(0,2),(1,2)) for a,b in product((0,1),repeat=2)]


if __name__ == '__main__':
    rules = set(product((0,1), repeat=4))
    assert {table(i) for i in range(16,32)} == rules
    for k in range(41):
        t = Q(k,160)
        assert sum(p for _,p in events(t)) == 1
        assert pairs(t) == pairs(Q(1,16))
        scores = {r: payoff(t,r) for r in rules}
        best = {r for r in rules if scores[r] == max(scores.values())}
        assert best == ({(0,0,1,1)} if k < 20 else
                        {(0,1,1,0)} if k > 20 else
                        {(0,a,1,b) for a,b in product((0,1),repeat=2)})
        if k == 20:
            assert all(payoff(t,table(i)) == payoff(t,table(i^16)) for i in range(16))
    witness(Q(1,16), 100, closed, Q(7,10))
    witness(Q(19,160), 100, closed, Q(1,2))
    witness(Q(21,160), 100, opened, Q(1,2))
    witness(Q(3,16), 100, opened, Q(4,5))
    witness(Q(3,16), 100, other, Q(1,2))
    witness(Q(1,5), 100, parity, Q(1,2))
    witness(Q(1,4), 100, parity, Q(3,5))
