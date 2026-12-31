"""Exact schedule counts and independent bond-state replay."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations_with_replacement, combinations
from math import prod

z = Q(41801,640000)
m = 1-z/2


def price(r, c):
    return 4*c*(m-r*(1-z))/(r*z*z)


def outcome(n, idle):
    f = [Q(1, 2**(n-i)) for i in idle]
    s = [1-x for x in f]
    return sum(prod(t) for t in combinations(s, 3))-3*prod(s), 2*sum(s)


def run(n):
    # Relative coordinates, idle edge at index zero. Count paths with
    # multiplicity three for a site draw that leaves the idle edge alone.
    paths = {(0,0,0,0): 1}
    states = {(0,0): Q(1)}
    cost = Q(0)
    for _ in range(n):
        moved = defaultdict(int)
        for (a,b,c,d), count in paths.items():
            moved[a+1,b,c,d] += 3*count
            moved[b,c,d,a+1] += count
        paths = moved
        for offset in (1,2,3):
            out = defaultdict(Q)
            for (idle, mask), p in states.items():
                bit = 1 << ((idle+offset)%4)
                if mask & bit:
                    out[idle,mask] += p
                else:
                    cost += p
                    out[idle,mask] += p/2
                    out[idle,mask|bit] += p/2
            states = out
        moved = defaultdict(Q)
        for (idle,mask), p in states.items():
            for site in range(4):
                moved[(idle+(site == idle))%4,mask] += p/4
        states = moved
    r, c = (sum(v*w for v,w in zip(values, paths.values()))/4**n
            for values in zip(*(outcome(n,k) for k in paths)))
    assert sum(paths.values()) == 4**n and sum(states.values()) == 1
    assert cost == c and r == sum(p for (_,b),p in states.items() if b.bit_count()>=3)
    return r,c


for n in range(2,17):
    q = Q(1,2**n)
    r0,c0 = outcome(n,(n,0,0,0))
    slopes = []
    for idle in combinations_with_replacement(range(n),4):
        if sum(idle) != n:
            continue
        r,c = outcome(n,idle)
        assert c-c0 >= 1-2*q and r > r0
        slopes.append((r-r0)/(c-c0))
    assert min(slopes) >= q*(1-q)
    r,c = run(n)
    assert r > r0 and c > c0
    assert (price(r,c) < price(r0,c0)) == (n <= 7)
    if n >= 8:
        assert max(slopes) < z*(1-q)**2/(12*m)
    if n == 7:
        assert 299 < price(r,c) < 300
    print(n, len(slopes), int(price(r0,c0))+1, int(price(r,c))+1)
