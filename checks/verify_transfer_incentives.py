"""Serial swaps. A busy backup adds one unit to doubled private wait."""
from itertools import combinations
from random import Random
from verify_transfer_congestion import base, many
from verify_transfer_recovery import users as protected


def ledger(rows):
    n = len(rows)+1
    cols = [sum((j in row)<<i for i,row in enumerate(rows)) for j in range(n)]
    loads = [c.bit_count() for c in cols]
    busy, full = [], []
    for c in cols:
        hits = [(c&d).bit_count() for d in cols]
        busy.append(sum((h>n//4)<<j for j,h in enumerate(hits)))
        full.append(sum((h>=n//4)<<j for j,h in enumerate(hits)))
    waiting = sum(x*(x-1)//2 for x in loads)
    spill = sum(max(0,(a&b).bit_count()-n//4) for a,b in combinations(cols,2))
    return waiting,spill,loads,busy,full


def improve(rows,seed,weight=1,capture=None):
    rows = list(map(set,rows))
    rng = Random(seed)
    n = len(rows)+1
    rounds = 0
    order = list(range(n-1))
    w,s,x,busy,full = ledger(rows)
    while True:
        best = 0
        rng.shuffle(order)
        for i in order:
            m = sum(1<<j for j in rows[i])
            for a in rows[i]:
                remain = m ^ (1<<a)
                removed = (remain&busy[a]).bit_count()
                for b in range(n):
                    if m>>b&1:
                        continue
                    diff = x[b]-x[a]+1 + weight*((remain&full[b]).bit_count()-removed)
                    if diff < best:
                        best = diff
                        choice = i,a,b
        if best == 0:
            if capture is not None:
                capture.extend(rows)
            return rounds,w,s,len(set(map(frozenset,rows)))
        i,a,b = choice
        rows[i].remove(a)
        rows[i].add(b)
        old = w+weight*s
        w,s,x,busy,full = ledger(rows)
        assert w+weight*s == old+best
        rounds += 1


import sys

if __name__ == "__main__":
    trapped = []
    for name,rows in (("design",base),("diverse",many),("protected",protected)):
        if "--small" not in sys.argv and ("--escape" not in sys.argv or name == "design"):
            result = improve(rows,115,capture=trapped if name == "design" else None)
            print(name, result,flush=True)
            assert result == {"design":(55,188457,2,115),"diverse":(533,188442,2335,115),
                              "protected":(0,188442,0,115)}[name]


def trial(seed,q):
    rng = Random(seed)
    rows = [set(range(4)) for _ in range(7)]
    w,s,x,busy,full = ledger(rows)
    for t in range(1,10001):
        i = rng.randrange(7)
        a = rng.choice(sorted(rows[i]))
        b = rng.choice(sorted(set(range(8))-rows[i]))
        mask = sum(1<<j for j in rows[i] if j != a)
        d = x[b]-x[a]+1+(mask&full[b]).bit_count()-(mask&busy[a]).bit_count()
        if d < 0 or (q is not None and (d == 0 or (q and rng.randrange(q**d)==0))):
            rows[i].remove(a)
            rows[i].add(b)
            prev = w+s
            w,s,x,busy,full = ledger(rows)
            assert w+s == prev+d
            if w == 36 and s == 0:
                return t
    return None


if __name__ == "__main__":
    for q in (None,0,4,16,64):
        times = [t for seed in range(20) if (t:=trial(seed,q)) is not None]
        print("q, successes, first/last hits", q,len(times),min(times,default=None),
              max(times,default=None),flush=True)
    # No target schedule, just private comparisons at the trapped design.
    if trapped:
        rng = Random(115)
        w,s,x,busy,full = ledger(trapped)
        neutral = gains = 0
        for t in range(1,200001):
            i = rng.randrange(115)
            row = trapped[i]
            a,b = rng.randrange(116),rng.randrange(116)
            if a not in row or b in row:
                continue
            mask = sum(1<<j for j in row if j!=a)
            d = x[b]-x[a]+1 + (mask&full[b]).bit_count()-(mask&busy[a]).bit_count()
            if d <= 0:
                neutral += d == 0
                gains += d < 0
                old = w+s
                row.remove(a)
                row.add(b)
                w,s,x,busy,full = ledger(trapped)
                assert w+s == old+d
                if w+s == 188442:
                    break
        print("large attempts, ties, gains, final wait/spill",t,neutral,gains,w,s)
