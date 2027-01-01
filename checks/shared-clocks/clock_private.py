"""Check hidden streams against actual event histories and renewal rewards."""
from collections import Counter
from fractions import Fraction as F
from math import comb
from random import Random
from clock_winding import run,rank
from clock_trial import cycle,wired

def streams(n,c,p,last):
    hist=run(n,c,p,last)
    h=[0]
    for i in range(n-1):
        h.append(h[-1]+(c>>i&1)+(p>>i&1)-1)
    w=c.bit_count()+p.bit_count()-n
    private=[]
    public=[]
    for k in range(-min(h),-min(h)+6):
        z=0
        for i in range(n):
            for v in hist[i][:k+h[i]+1]:
                z ^= v
            if i<n-1:
                private.append(hist[i][k+h[i]])
        public.append(z)
    assert rank(private+public)==len(private)+rank(public)
    assert rank([x^public[0] for x in public[1:]])==(5 if w else 0)
    # An initial pending consumer can supply a constant random offset.
    pending=(c^p)!=(1<<n)-1
    assert rank(public)==(6 if w else int(pending))
    return public,private

def budgets(n):
    addr=Counter()
    for a in range(2):
        for b in range(2):
            counts=Counter()
            for word in range(1<<(n-1)):
                z=a
                code=0
                for j in range(n-1):
                    v=word>>j&1
                    code |= (z^v)<<j
                    z=v
                assert ((code.bit_count()+int(z!=b))%2)==a^b
                counts[code]+=1
            assert len(counts)==1<<(n-1)
            assert max(counts.values())==1
            addr=Counter(v%n for v in counts)
            if n==11:
                cells=Counter((bool(v&3),bool(v&12),not(v&496),v>>9) for v in counts)
                for (u,v,g,r),m in cells.items():
                    assert m==(3 if u else 1)*(3 if v else 1)*(1 if g else 31)
    assert min(addr.values())>0 and len(addr)==n
    assert max(addr.values())-min(addr.values())<=1

def value(n,q,t):
    d=F(3,4)
    A,U=1-(1-d)**2,2*d/(1+d)
    g=cycle(t,True,d,q)
    b=cycle(t,False,d,q)
    if not b:
        return U+(A-U)*F(comb(n,n//2),2**n-2)
    if not g:
        return A
    total=0
    for k in range(1,n):
        m=comb(n,k)
        total+=F(m,2**n-2)*(m*g[1]+(2**n-m)*b[1])/(m*g[0]+(2**n-m)*b[0])
    return total

def contest(n,q):
    vals={t:value(n,q,t) for t in range(256) if not t&64}
    net={t:v-F(min(b.bit_count() for b in range(8) if wired(t,b)),500)
         for t,v in vals.items()}
    path=[0,21,17,1,3]
    assert all(net[a]<net[b] for a,b in zip(path,path[1:]))
    assert all(net[t]<net[3] for t in net if t!=3)
    print(n,[round(float(net[t]),9) for t in path],float(net[21]-net[0]))

if __name__=='__main__':
    rng=Random(42)
    for n in (5,11):
        budgets(n)
        cases=([(c,p) for c in range(1,31) for p in range(32)] if n==5 else
               [(rng.randrange(1,2047),rng.randrange(2048)) for _ in range(1024)])
        for c,p in cases:
            assert streams(n,c,p,False)==streams(n,c,p,True)
        contest(n,F(1,16 if n==5 else 32))
    print('1984 pairs of six-row histories passed')
