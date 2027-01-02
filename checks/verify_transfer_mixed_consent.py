"""Known partner types and exact continuation values in mixed pairs."""
import verify_transfer_exit as base

# W accepts ties, S insists on strict gains. Outcomes are independent.
values = [(0,)*4 for _ in base.tables]
scale = 1
signs = {}
cutoffs = {}
for t in range(1,base.HORIZON+1):
    scale *= base.den
    nxt = []
    for b, rows in enumerate(base.tables):
        ss = ww = ws = sw = scale if b >= 2*base.threshold else 0
        for w,i,j,k in rows:
            left, right = values[i][0], values[j][0]
            private, shared, weak, strict = values[k]
            assert private <= max(left,right)
            ss += w*left
            ww += w*(shared if shared >= max(left,right) else left)
            stay = weak >= left and strict > right
            ws += w*(weak if stay else left)
            sw += w*(strict if stay else right)
        assert min(ww, ws, sw) >= ss
        nxt.append((ss,ww,ws,sw))
    values = nxt
    ss,ww,ws,sw = values[base.top]
    if t >= 3:
        assert ss < ws < sw < ww
        slope = min(ww-sw,ws-ss)
        first = 3 + (sw-ws)//slope
        assert (first-3)*slope <= sw-ws < (first-2)*slope
        cutoffs.setdefault(first,[]).append(t)
    if t == 2:
        assert ss == ws < sw == ww
    sign = lambda x: (x>0)-(x<0)
    signs.setdefault((sign(ws-ss),sign(ww-sw)),[]).append(t)
    if t in (2,3,4,5,10,25,50,100):
        print(t, *(round(x/scale,10) for x in (ss,ww,ws,sw,ws-ss,ww-sw)))
assert all((a,b)==(row[4],row[3]) for (a,b,_,_),row in zip(values,base.values))
print("signs",[(k,min(v),max(v),len(v)) for k,v in signs.items()])
print("population cutoffs",[(k,min(v),max(v),len(v)) for k,v in cutoffs.items()])
assert cutoffs[3][-1] == 100
print("three-member minimum margin",float(base.F(min(ww-sw,ws-ss)+ws-sw,2*scale)))
