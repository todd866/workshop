"""Optimise four forward choices and four receipt flags at fixed error."""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
from verify_repair_token import run, m, z

b = Q(1,100000)
q = Q(1,100)
x = (q-b)/(1-b)
fee = Q(1,5000)
K = Q(1,1000)


def channel(routes, flags, j):
    miss = cost = Q(0)
    for w,loss in ((j,(1,1)), (b-j,(1,x)), (b-j,(x,1)), (1-2*b+j,(x,x))):
        live = unseen = Q(1)
        for route,ack in zip(routes,flags):
            p = loss[route]
            cost += w*live*(1+ack*(1-p))
            unseen *= p
            live *= 1-ack*(1-p)*(1-q)
        miss += w*unseen
    return miss,cost


@lru_cache(None)
def repair(miss):
    r,c,h,_ = run(14,miss)
    return (m-r*(1-z))/(1-r*m),c,h


def compare(j):
    opts = {}
    for routes in product(range(2),repeat=4):
        vals = [channel(routes,flags,j) for flags in product(range(2),repeat=4)]
        assert len({v[0] for v in vals}) == 1
        miss,traffic = min(vals)
        assert (miss,traffic) == channel(routes,(1,1,0,0),j)
        w,c,h = repair(miss)
        opts[routes] = (184-c-h*traffic*fee)*w-184*m
    one = opts[0,0,0,0]
    two = opts[0,1,0,1]
    assert one < 0 and two == max(opts.values())
    assert (two == one) == (j == b)
    print(float(j/b),float(one),float(two),float(two-K))
    return two


# On the balanced ABAB schedule, perturb only the four-way law.
def delivery_law(delta):
    atoms = {}
    for bits in product((0,1),repeat=4):
        prob = Q(1)
        for pair in (bits[::2],bits[1::2]):
            k = sum(pair)
            prob *= b*(k==2)+(1-b)*x**k*(1-x)**(2-k)
        atoms[bits] = prob + (-1)**sum(bits)*delta
    assert min(atoms.values()) >= 0 and sum(atoms.values()) == 1
    return atoms


def fourth(delta):
    atoms = delivery_law(delta)
    triples = [{t[:i]+t[i+1:]: v+atoms[t[:i]+(1,)+t[i+1:]]
                for t,v in atoms.items() if not t[i]} for i in range(4)]
    miss = atoms[1,1,1,1]
    bills = {}
    for flags in product(range(2),repeat=4):
        traffic = Q(0)
        for bits,prob in atoms.items():
            live = Q(1)
            for fail,ack in zip(bits,flags):
                traffic += live*prob*(1+ack*(1-fail))
                live *= 1-ack*(1-fail)*(1-q)
        bills[flags] = traffic
    traffic = min(bills.values())
    assert traffic == bills[1,1,0,0]
    assert miss == channel((0,1,0,1),(1,1,0,0),b*b)[0]+delta
    w,c,h = repair(miss)
    net = (184-c-h*traffic*fee)*w-184*m-K
    print('four-way',float(miss),float(traffic),float(net))
    return triples,traffic,net


def no_failure_bounds(n,prob):
    """Bonferroni bounds after 13 and 14 terms, with exact fractions."""
    term = total = Q(1)
    for k in range(1,15):
        term *= -(n-k+1)*prob/k
        total += term
    return total-term,total


def certificate(n):
    p = channel((0,1,0,1),(1,1,0,0),b*b)[0]
    t = p + Q(2,10000000)
    lo,hi = no_failure_bounds(n,p)
    low,high = no_failure_bounds(n,t)
    # A particular string with one failure favours the higher rate.
    # Replacing further successes by failures increases that likelihood ratio.
    assert t*no_failure_bounds(n-1,t)[0] > p*no_failure_bounds(n-1,p)[1]
    return (1+lo-high)/2,(1+hi-low)/2


if __name__ == '__main__':
    assert b + (1-b)*x == q
    assert compare(b*b) > K
    assert compare(b) < 0
    for i in (1,2,3,5,10):
        assert (compare(b*i/100) > K) == (i == 1)

    base = fourth(Q(0))
    changed = fourth(Q(2,10000000))
    assert base[:2] == changed[:2] and base[2] > 0 > changed[2]

    assert certificate(3699135)[1] < Q(3,4) < certificate(3699136)[0]
    print('first 75 percent from binary outcomes at equal priors',3699136)
