"""Independent event simulation and finite binary rank tests. No packages."""
from collections import Counter
from math import comb

def rank(rows):
    pivots = {}
    for v in rows:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)

def sinks(n,c):
    return [i for i in range(n) if c >> ((i-1)%n)&1 and not (c>>i&1)]

def run(n,c,p,last):
    # A symbolic mask is a set of distinct incoming random bits, combined by XOR.
    full=(1<<n)-1
    box=[1<<i if ((c^p)>>i&1)==0 else 0 for i in range(n)]
    history=[[] for _ in range(n)]
    while min(map(len,history)) < 2*n+5:
        i=sinks(n,c)[-1 if last else 0]
        row=0
        for j in ((i-1)%n,i):
            if (p>>j&1)==(i==j):
                assert not box[j]
                # Two producer ports can fire at the same site. Give each its own bit.
                box[j]=1<<(n*(1+len(history[i]))+j)
                row ^= box[j]
            else:
                assert box[j]
                row ^= box[j]
                box[j]=0
            c ^= 1<<j
        history[i].append(row)
        assert 0<c<full
    return [r[:2*n+5] for r in history]

def check(n):
    full=(1<<n)-1
    hits=Counter()
    for c in range(1,full):
        for p in range(full+1):
            rows=run(n,c,p,False)
            assert rows==run(n,c,p,True)
            shifts=[(c>>i&1)+(p>>i&1)-1 for i in range(n)]
            w=sum(shifts)
            assert w==c.bit_count()+p.bit_count()-n
            h=[0]
            for q in shifts[:-1]:
                h.append(h[-1]+q)
            for k in range(n,n+5):
                val=0
                for i in range(n):
                    val ^= rows[i][k+h[i]]
                assert val.bit_count()==(2 if w else 0)
            r=rank([x for row in rows for x in row[:5]])
            assert 5*n-r==(0 if w else max(0,5-max(h)+min(h)))
            if not w:
                hits[p]+=1
    for p in range(full+1):
        assert hits[p]==(comb(n,p.bit_count()) if 0<p<full else 0)
    return (full-1)*(full+1),sum(hits.values())

if __name__=='__main__':
    print([check(n) for n in range(3,8)])
