"""Charge a chooser's reserve before its next independent search."""
from collections import defaultdict
from functools import cache
from verify_transfer_memory_value import F, tables, top, den, ready, yes, access
from verify_transfer_exit import short, long, COST


def law(b):
    return long if ready(b) else short if b >= 2*COST else [(F(1), 0)]


@cache
def future(b, fee, partner):
    # Half ticks. Keep the uncapped sum until the pooled vote.
    a = b-fee
    assert a >= 0
    score = F(0)
    for u,x in law(a):
        for v,y in law(b):
            i,j = a+2*x,b+2*y
            k = (i+j)//2  # floor preserves the integer access threshold
            assert min(i,j) >= 0
            share = partner is not None and yes(True,i,k) and yes(partner,j,k)
            score += u*v*ready(k if share else i)
    if fee == 0 and partner is not None:
        assert score == access(b,partner)
    return score


def trials(p):
    rows = defaultdict(F)
    for w,i,j,k in tables[top]:
        for kind,q in ((True,p),(False,1-p)):
            renew = yes(True,i,k) and yes(kind,j,k)
            rows[renew,k if renew else i,ready(j)==ready(k),kind] += q*F(w,den)
    assert sum(rows.values()) == 1
    return rows


def compare(p,fee):
    rows = trials(p)
    gross, paid = defaultdict(F), defaultdict(F)
    outside = F(0)
    for (r,b,t,x),u in rows.items():
        for (s,c,h,y),v in rows.items():
            if r and s and b == c:
                blind = future(b,0,x)
                pick = y if h and not t else x
                gross[b] += u*v*(future(b,0,pick)-blind)
                paid[b] += u*v*(future(b,fee,pick)-blind)
            else:
                outside += u*v*(future(b,fee,None)-future(b,0,None))
    for b in paid:
        def mass(t,k):
            return rows[True,b,t,k]
        t,u,v = mass(True,True),mass(False,True),mass(False,False)
        assert mass(True,False) == 0
        h,l = future(b,fee,True), future(b,fee,False)
        h0,l0 = future(b,0,True), future(b,0,False)
        assert gross[b] == t*v*(h0-l0)
        assert paid[b] == t*v*(h-l)+(t+u+v)*((t+u)*(h-h0)+v*(l-l0))
    return gross,paid,outside


p = F(1,2)
g,_,_ = compare(p,0)
print("gross",[(b/2,float(v)) for b,v in sorted(g.items())])
assert {b for b in g if g[b]} == {414,418,445,529}
assert 83*sum(g.values()) < 100*g[529] < 84*sum(g.values())
last = None
for f in range(0,73):
    _,paid,outside = compare(p,f)
    pair = sum(paid.values())
    now = pair,pair+outside
    assert (pair > 0) == (f <= 25)
    assert (pair+outside > 0) == (f <= 7)
    if f == 19:
        assert now[0] > last[0]
    if now != last:
        print("fee",f/2,"matched only, always",*(float(x) for x in now))
    last = now
