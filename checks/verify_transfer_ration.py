"""Finite seasons with two requests competing for a single reserve."""
from itertools import product
from math import lcm
from fractions import Fraction as Q
from verify_transfer_selection import label, nearby, kernels, nodes, size
from verify_transfer_concurrent import weights, returns


def distribution(rows, pair, horizon, fee, scaleUnit, limit):
    # Charges in credits, including all attempted edits after the first.
    i,j = pair
    den = lcm(*(p.denominator for a in (i,j) for row in rows[a].values()
                for p in row.values()))
    trans = {}
    for g in nodes:
        d = {}
        def add(h,x,v):
            d[h,x] = d.get((h,x),0)+v
        for r in returns(g):
            if r >= 0:
                add(g,0,99*den)
            a = i if r < 0 else j
            for h,p in rows[a][g].items():
                add(h,scaleUnit*max(0,-r)+fee*(size[a]-1),
                    (100 if r < 0 else 1)*(den//p.denominator)*p.numerator)
        assert sum(d.values()) == 600*den
        trans[g] = [(h,x,v) for (h,x),v in d.items()]
    # Pack coefficients into non-overlapping binary fields.
    scale = 220*(600*den)**horizon
    width = scale.bit_length()
    cutoff = (1 << (width*(limit+1)))-1
    mass = dict(weights)
    for _ in range(horizon):
        nxt = dict.fromkeys(nodes,0)
        for g,total in mass.items():
            for h,x,v in trans[g]:
                nxt[h] += (total*v) << (width*x)
        mass = {g:v & cutoff for g,v in nxt.items()}
    poly = sum(mass.values())
    mask = (1<<width)-1
    result = []
    while poly:
        result.append(poly & mask)
        poly >>= width
    assert sum(result) <= scale
    if limit >= horizon*(21*scaleUnit+8*fee):
        assert sum(result) == scale
    return result,scale


def check():
    rows = kernels()
    pool = list(product(range(17),repeat=2))
    for t,fee,unit in ((4,0,1),(12,0,1),(12,1,1),(12,1,10)):
        budgets = (18,36,54,72,90,108,144,180) if unit==1 else (72,)
        limit = max(budgets)*unit if unit>1 else 29*t
        ds = {g:distribution(rows,g,t,fee,unit,limit) for g in pool}
        for credits in budgets:
            c = credits*unit
            private,shared = {},{}
            for g,(p,n) in ds.items():
                s = sum(p[:c+1])
                joint = sum(x*sum(p[:c-i+1]) for i,x in enumerate(p[:c+1]) if x)
                private[g] = Q(sum(p[:c//2+1]),n)
                shared[g] = Q(2*s*n-s*s+joint,2*n*n)
                assert private[g] <= shared[g] <= 1
            best = max(pool,key=shared.get)
            peaks = [g for g in pool if all(shared[g]>=shared[h] for h in nearby(g))]
            print(t,Q(fee,unit),credits,label(best),len(peaks),
                  *[round(float(x),8) for x in (shared[best],private[best],shared[16,0],shared[0,0])],
                  sum(x==shared[best] for x in shared.values()),label(max(pool,key=private.get)))
            if t==12 and unit==1 and credits==72:
                assert label(best)==("1/1" if fee else "9R/1")
                assert sum(x==shared[best] for x in shared.values())==1


if __name__ == "__main__":
    check()
