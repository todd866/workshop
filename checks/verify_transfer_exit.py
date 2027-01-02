"""Repeated bilateral consent, with exit to separate fixed policies."""
from verify_transfer_insurance import CAP, COST, threshold, HORIZON, D, short, long, solo, pool, F

# b is the individual balance in half ticks. Splitting always remains exact.
top = 2 * CAP
den = D * D
tables = []
for b in range(top + 1):
    law = long if b >= 2*threshold else short
    if b < 2*COST:
        law = [(F(1),0)]
    rows = []
    for p,x in law:
        for q,y in law:
            weight = p*q*den
            assert weight.denominator == 1
            i,j,k = (min(top,z) for z in (b+2*x,b+2*y,b+x+y))
            assert min(i,j,k) >= 0
            rows.append((int(weight),i,j,k))
    assert sum(w for w,*_ in rows) == den
    tables.append(rows)

# Separate, binding, consent before each draw, consent after seeing both
# outcomes, and the latter with ties resolved against continuation.
values = [(0,)*6 for _ in tables]
scale = 1
for t in range(1,HORIZON+1):
    scale *= den
    nxt = []
    for b, rows in enumerate(tables):
        now = scale if b >= 2*threshold else 0
        own = lock = pre = post = strict = same = now
        for w,i,j,k in rows:
            a,c = values[i][0], values[j][0]
            _,v,u,r,s,z = values[k]
            assert s <= max(a,c)
            own += w*a
            lock += w*v
            pre += w*u
            post += w*(r if r >= max(a,c) else a)
            same += w*(z if z > max(a,c) or (i == j and z >= max(a,c)) else a)
            strict += w*(s if s > max(a,c) else a)
        assert post >= own == strict == same
        nxt.append((own,lock,max(pre,own),post,strict,same))
    values = nxt
    if t == 1:
        assert any(i == 540 and j == 144 and k == 414 and w > 0 for w,i,j,k in tables[top])
        assert values[540][0] == values[414][3] == scale and values[144][0] == 0
    if t in (2,5,10,25,50,100):
        print("horizon",t,*(round(x/scale,8) for x in values[top]))
assert F(values[top][0],scale) == solo
assert F(values[top][1],scale) == pool(F(0))[0]
own,lock,pre,post,strict,same = values[top]
assert pre > lock > post > strict == own
