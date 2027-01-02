"""Fixed public continuation benchmarks without observing partner type."""
import verify_transfer_mixed_consent as known
from verify_transfer_mixed_consent import base


def solve(numer, denom):
    # V is private value, J the W-W benchmark, four realised payoffs follow.
    v = [(0,)*6 for _ in base.tables]
    scale = 1
    signs = {}
    for t in range(1, base.HORIZON+1):
        scale *= base.den
        nxt = []
        for b, rows in enumerate(base.tables):
            own = joint = ww = ws = sw = ss = scale if b >= 2*base.threshold else 0
            for w,i,j,k in rows:
                a,c = v[i][0], v[j][0]
                solo, full, p,q,r,s = v[k]
                mark = (denom-numer)*solo + numer*full
                x,y = denom*a,denom*c
                assert solo <= max(a,c)
                own += w*a
                joint += w*(full if full >= max(a,c) else a)
                ww += w*(p if mark >= max(x,y) else a)
                ss += w*(s if mark > max(x,y) else a)
                stay = mark >= x and mark > y
                ws += w*(q if stay else a)
                sw += w*(r if stay else c)
            if numer == 0:
                assert own == ws == ss
            if numer == denom:
                assert joint == ww
            nxt.append((own,joint,ww,ws,sw,ss))
        v = nxt
        _,_,ww,ws,sw,ss = v[base.top]
        if t >= 3:
            assert ws == ss < sw
            assert (ww > sw if numer == 0 else ww == sw)
        sign = lambda x: (x>0)-(x<0)
        signs.setdefault((sign(ws-ss),sign(ww-sw)),[]).append(t)
        if t in (2,3,10,50,100):
            print(numer,denom,t,*(round(z/scale,10) for z in (ww,ws,sw,ss,ws-ss,ww-sw)))
    assert all(row[:2] == (old[0],old[3]) for row,old in zip(v,base.values))
    print("signs",[(k,min(ts),max(ts),len(ts)) for k,ts in signs.items()])

    # A common reveal occurs before any encounters, independently of types.
    assert scale == known.scale
    def endpoints(a,b,c,d):
        # N = 3. Left endpoint has one W, right has two.
        return (b-d+b-c, a-c+b-c)
    public = endpoints(known.ww,known.ws,known.sw,known.ss)
    hidden = endpoints(ww,ws,sw,ss)
    assert min(public)>0 and hidden[0]<0
    cutoff = max(base.F(-x,y-x) for x,y in zip(hidden,public) if x < 0)
    assert min((1-cutoff)*x+cutoff*y for x,y in zip(hidden,public)) == 0
    print("reveal cutoff",numer,denom,float(cutoff))


for fraction in ((0,1),(1,2),(1,1)):
    solve(*fraction)
