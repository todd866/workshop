"""Two equal shareholders. Compare common and independent encounters."""
from collections import defaultdict
from verify_transfer_settlement import laws, TRANS, CAP, COST, HORIZON, F, D, run

threshold = 198
linked = dict(laws(100))["linked"]
short = [(F(w,D),d) for w,d in TRANS[1]]
long = [(p,d+z) for p,d,z in linked]


def pair(law, rho, den):
    weights = defaultdict(F)
    for p,x in law:
        weights[2*x] += rho*p
        for q,y in law:
            weights[x+y] += (1-rho)*p*q
    assert sum(weights.values()) == 1
    assert sum(v*p for v,p in weights.items()) == 2*sum(p*x for p,x in law)
    assert all((p*den).denominator == 1 for p in weights.values())
    return [(x,int(p*den)) for x,p in weights.items() if p]


def pool(rho, fee=0):
    den = D*D*rho.denominator
    low, high = (pair(law,rho,den) for law in (short,long))
    cap = 2*CAP
    dist = {cap:1}
    uses = 0
    drift = 0
    for _ in range(HORIZON):
        nxt = defaultdict(int)
        uses *= den
        drift *= den
        for b,m in dist.items():
            if b < 2*COST + fee:
                nxt[b] += den*m
                continue
            if b >= 2*threshold + fee:
                uses += m*den
            for delta,w in (high if b >= 2*threshold + fee else low):
                assert b + delta - fee >= 0
                drift += w*m*(delta-fee-max(0,b+delta-fee-cap))
                nxt[min(cap,b+delta-fee)] += w*m
        dist = nxt
    scale = den**HORIZON
    assert sum(dist.values()) == scale
    assert sum(b*m for b,m in dist.items()) == cap*scale + drift
    return F(uses,scale), F(sum(m for b,m in dist.items() if b<2*COST + fee),scale)


solo, loss, _, debt = run(linked,threshold)
assert debt == 0 and pool(F(1)) == (solo,loss)
print("separate",float(solo),float(loss),"both lost iid",float(loss**2))
for rho in (F(0),F(1,4),F(1,2),F(3,4),F(9,10),F(99,100)):
    uses,risk = pool(rho)
    assert uses > solo and risk < loss
    print("common",float(rho),"uses",float(uses),"risk",float(risk))
for rho in (F(0), F(1,2), F(9,10)):
    for fee in (1, 4, 8, 12, 16):
        uses,risk = pool(rho, fee)
        print(float(rho), fee, round(float(uses),4), round(float(risk),5))
