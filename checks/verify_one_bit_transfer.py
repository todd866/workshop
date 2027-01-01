"""All fixed deterministic binary readers on the four potential deliveries."""
from math import isqrt, lcm
from verify_route_diversity import Q, delivery_law, certificate

n = 3699136
P = delivery_law(Q(0))
T = delivery_law(Q(2,10000000))
den = lcm(*(v.denominator for law in (P,T) for v in law.values()))
# Complementing the output changes nothing. Keep 1111 outside each set.
words = sorted(P)[:-1]
full = (1 << len(words))-1
parity = sum(1<<i for i,w in enumerate(words) if sum(w)%2)
triple = sum(1<<i for i,w in enumerate(words) if sum(w)==3)


def totals(law):
    values = [0]
    for w in words:
        a = int(den*law[w])
        values.extend([v+a for v in values])
    return values


def run():
    ps,ts = totals(P),totals(T)
    assert len(ps) == len(ts) == 32768
    best = worst = -1
    for mask,(p,t) in enumerate(zip(ps,ts,strict=True)):
        diff = abs(t-p)
        if diff > best:
            best,winners = diff,[mask]
        elif diff == best:
            winners.append(mask)
        if mask == full:
            continue
        # Rounding each square root down gives an upper bound on 1-affinity.
        loss = den-isqrt(p*t)-isqrt((den-p)*(den-t))
        if loss > worst:
            worst,which = loss,mask
    assert winners == [parity] and best == 8*abs(ps[full]-ts[full])
    p,t = ps[full],ts[full]
    rare = den-isqrt(p*t)-isqrt((den-p)*(den-t))
    assert rare > worst and 2*n*worst*1000**2 < 388**2*den
    # A decision with TV >= 1/2 requires affinity <= sqrt(3)/2.
    required = (Q(13397,100000)*den-n*worst)/(rare-worst)
    assert 4*86603**2 > 3*100000**2
    assert required > 1427232
    print("32768 readers modulo complement, expected rare reads exceed",float(required))
    assert Q(den-ps[full],den) == P[1,1,1,1]
    assert Q(den-ts[full],den) == T[1,1,1,1]
    assert certificate(n-1)[1] < Q(3,4) < certificate(n)[0]
    for law in (P,T):
        reads = sum(v*next((i+1 for i,b in enumerate(w) if not b),4)
                    for w,v in law.items())
        assert Q(1010101,10**6) < reads < Q(1010102,10**6)


if __name__ == '__main__':
    run()
