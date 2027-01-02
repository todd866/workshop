"""Public evidence from renewals, with independent draws and no type labels."""
import verify_transfer_exit as base

# Private, optimistic WW, static private WW, mixed WS and SW, then
# WW after one proof, WW before two proofs, WW before one proof,
# mixed WS/SW under the one-proof switch, optimistic WS/SW.
v = [(0,)*12 for _ in base.tables]
scale = 1
for t in range(1,base.HORIZON+1):
    scale *= base.den
    nxt = []
    for b,rows in enumerate(base.tables):
        now = scale if b >= 2*base.threshold else 0
        own = full = static = ws = sw = partial = both = either = ew = es = ow = os = now
        reversed_role = now
        for w,i,j,k in rows:
            a,c = v[i][0],v[j][0]
            m,f,p,q,r,u,z,e,l,h,g,d = v[k]
            own += w*a
            full += w*(f if f >= max(a,c) else a)
            ow += w*(g if f >= a and f > c else a)
            os += w*(d if f >= a and f > c else c)
            assert m <= max(a,c)
            accept = m >= max(a,c)
            mixed = m >= a and m > c
            static += w*(p if accept else a)
            ws += w*(q if mixed else a)
            sw += w*(r if mixed else c)
            # partial tracks the focal payoff when one W is confirmed.
            # Its role matters only to the other member's tie flag.
            partial += w*((f if m == c else u) if accept else a)
            reversed_role += w*((f if m == a else u) if accept else a)
            both += w*((f if m == a == c else u) if accept else a)
            either += w*(f if accept else a)
            ew += w*(g if mixed else a)
            es += w*(d if mixed else c)
        assert ws == own and partial == reversed_role
        nxt.append((own,full,static,ws,sw,partial,both,either,ew,es,ow,os))
    v = nxt
    if t in (2,3,5,10,50,100):
        print("votes",t,*(round(x/scale,7) for x in v[base.top]))
assert all(row[:2] == (old[0],old[3]) for row,old in zip(v,base.values))

# At the private benchmark every surviving encounter has at least one
# zero margin. Thus an automatic switch after round one acts identically.
own, full, static, ws, sw, partial, both, either, ew, es, ow, os = v[base.top]
assert ws == own < sw < both < either < full
assert es-ew > 0 and es-ew < min(either-es, ew-own)
print("N=3 endpoint gaps",float(base.F(2*ew-own-es,2*scale)),
      float(base.F(either+ew-2*es,2*scale)))
