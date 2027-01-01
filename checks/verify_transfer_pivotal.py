"""Audit the marginal backup delay of every exchange, including rejected ones."""
from collections import Counter, defaultdict
from itertools import combinations
from verify_transfer_trade import base, many, ledger, improve, private, scan


def audit(rows, record=None):
    cols = [sum((j in row)<<i for i,row in enumerate(rows)) for j in range(116)]
    near = [sum(((x&y).bit_count()==29)<<j for j,y in enumerate(cols)) for x in cols]
    edge = [sum(((x&y).bit_count()==30)<<j for j,y in enumerate(cols)) for x in cols]
    _,_,loads,busy,_ = ledger(rows)
    bygroup = defaultdict(Counter)
    signs = {}
    witness = None
    minprice = 0
    gain = Counter()

    def delay(cs):
        return sum(r for a,b in combinations(cs,2) if (r:=(a&b).bit_count())>29)

    before = delay(cols)

    def observe(i,j,a,b,u,v,di,dj):
        nonlocal witness, minprice
        delta = di+dj
        alarms = ((near[b]&u).bit_count() + (near[a]&v).bit_count()
                  - (edge[a]&u).bit_count() - (edge[b]&v).bit_count())
        net = delta + 29*alarms
        sign = (net>0)-(net<0)
        if net < 0:
            gain["all"] += 1
            gain["missed"] += delta >= 0
        if delta >= 0:
            return
        if record is not None:
            record(di,dj,net)
        bygroup["joint"][sign] += 1
        if max(di,dj)<=0:
            bygroup["willing"][sign] += 1
        if max(di,dj)<0:
            bygroup["strict"][sign] += 1
        if net>0:
            minprice = max(minprice,(-delta+alarms-1)//alarms)
        key = di,dj
        if (key,-sign) in signs and sign and witness is None:
            witness = key, signs[key,-sign], (i,j,a,b,net)
        signs[key,sign] = i,j,a,b,net
        # Independent count on the complete modified incidence matrix.
        updated = cols.copy()
        updated[a] ^= (1<<i)|(1<<j)
        updated[b] ^= (1<<i)|(1<<j)
        assert delay(updated)-before == net
        flags = list(busy)
        for r in (a,b):
            for k,c in enumerate(updated):
                bit = (updated[r]&c).bit_count()>29
                flags[r] = (flags[r]&~(1<<k)) | (bit<<k)
                flags[k] = (flags[k]&~(1<<r)) | (bit<<r)
        for k,old,new,d in [(i,a,b,di),(j,b,a,dj)]:
            assert private((rows[k]-{old})|{new},loads,flags)-private(rows[k],loads,busy)==d

    result = scan(rows,observe)
    assert sum(bygroup["joint"].values()) == result[1]
    print(dict(bygroup),gain,"veto price",minprice,"witness",witness,flush=True)


if __name__ == "__main__":
    for start in (base,many):
        rows = []
        print("endpoint",improve(start,115,capture=rows),flush=True)
        audit(rows)
