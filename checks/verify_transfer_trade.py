"""Enumerate all load-preserving bilateral exchanges at two local minima."""
from itertools import combinations
from verify_transfer_incentives import base, many, ledger, improve


def private(row, x, busy):
    return sum(x[a]-1 for a in row) + sum((busy[a]>>b)&1 for a,b in combinations(row,2))


def scan(rows, observe=None):
    w,s,x,busy,full = ledger(rows)
    masks = [sum(1<<a for a in r) for r in rows]
    total = good = willing = strict = 0
    best = {}
    for i,j in combinations(range(len(rows)),2):
        common = masks[i]&masks[j]
        u,v = masks[i]^common,masks[j]^common
        for a in rows[i]-rows[j]:
            ua = u^(1<<a)
            share = x[a]+(common&busy[a]).bit_count()
            left = (ua&busy[a]).bit_count()
            for b in rows[j]-rows[i]:
                vb = v^(1<<b)
                shift = x[b]+(common&busy[b]).bit_count()-share
                di = shift+(ua&full[b]).bit_count()-left
                dj = -shift+(vb&full[a]).bit_count()-(vb&busy[b]).bit_count()
                if observe is not None:
                    observe(i,j,a,b,ua,vb,di,dj)
                total += 1
                if total == 1 or total % 500000 == 0:
                    best["sample"+str(total)] = (di+dj,i,j,a,b,di,dj)
                if di+dj >= 0:
                    continue
                good += 1
                willing += max(di,dj) <= 0
                strict += max(di,dj) < 0
                for key in ("all","willing","strict"):
                    if key == "willing" and max(di,dj)>0 or key == "strict" and max(di,dj)>=0:
                        continue
                    if key not in best or di+dj < best[key][0]:
                        best[key] = (di+dj,i,j,a,b,di,dj)
    print("trades, gains, willing, strict",total,good,willing,strict,{k:v for k,v in best.items() if not k.startswith("sample")},flush=True)
    for diff,i,j,a,b,di,dj in best.values():
        after = rows.copy()
        after[i] = (rows[i]-{a})|{b}
        after[j] = (rows[j]-{b})|{a}
        ww,ss,xx,bb,_ = ledger(after)
        assert x == xx and w == ww and ss-s == diff
        if diff < 0:
            external = [private(after[k],xx,bb)-private(rows[k],x,busy)
                        for k in range(len(rows)) if k not in (i,j)]
            print("trade, nontraders helped/hurt/net", i,j,
                  sum(v<0 for v in external),sum(v>0 for v in external),sum(external))
        for k,d in [(i,di),(j,dj)]:
            assert private(after[k],xx,bb)-private(rows[k],x,busy) == d
    return total,good,willing,strict


if __name__ == "__main__":
    for start,expected in [(base,(5610059,0,0,0)),(many,(5656228,400,77,24))]:
        rows = []
        print("endpoint",improve(start,115,capture=rows),flush=True)
        assert scan(rows) == expected
