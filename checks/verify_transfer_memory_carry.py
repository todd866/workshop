"""Can a single shared reserve pay for a vote record before matching?"""
from collections import defaultdict
from verify_transfer_memory_budget import F, trials, future, ready, yes, long, top, compare

rows = trials(F(1,2))
# Retain the second pair's joint overflow before clipping.
events = defaultdict(F)
for a,x in long:
    for b,y in long:
        i,j,k = (min(top,z) for z in (top+2*x,top+2*y,top+x+y))
        for partner in (False,True):
            r = yes(True,i,k) and yes(partner,j,k)
            spill = max(0,x+y) if r else 0  # total excess in whole ticks
            events[(r,k if r else i,ready(k)==ready(j),partner),spill] += a*b/2
assert all(sum(v for (e,s),v in events.items() if e == row) == u
           for row,u in rows.items())
assert sum(events.values()) == 1
assert all(b == top and t and y for ((_,b,t,y),s),w in events.items() if s and w)
renew = sum(w for ((r,*_),s),w in events.items() if r)
gross = sum(compare(F(1,2),0)[0].values())


def gain(policy, local=False):
    value = F(0)
    for (r,b,_,x),u in rows.items():
        for ((q,c,t,y),s),v in events.items():
            if r and q and b == c and (not local or s) and policy[int(t)]:
                value += u*v*(future(b,0,y)-future(b,0,x))
    return value


values = {p:gain(p) for p in ((0,0),(0,1),(1,0),(1,1))}
assert values == {(0,0):0,(0,1):gross,(1,0):-gross,(1,1):0}
assert all(gain(p,True) == 0 for p in values)
print("renewal",float(renew),"gross",float(gross))
last = None
for fee in range(1,146):
    def step(full):
        return sum(w for ((r,*_),s),w in events.items()
                   if s >= fee or (full and not r))
    s = step(False)
    assert step(True) == s+1-renew
    q = s/renew
    assert (1-q)*s+q*step(True) == q
    assert (q > 0) == (fee <= 144)
    if s != last:
        print("price",fee,"source",float(s),"charged",float(q),
              "gain per million",float(q*gross*10**6))
    last = s
