"""Check the feedback independently of any sampled trajectory."""
from collections import Counter
from fractions import Fraction as F
from itertools import product

def trial(stock, armed, d, route):
    # State is after the last arrival. A drain interval precedes every new probe.
    for a,b in product((0,1), repeat=2):
        w=(d if a else 1-d)*(d if b else 1-d)
        before=stock & ~(a+2*b)
        rejected=bool(before & (1<<route))
        yield (before|(1<<route),before==0), armed and rejected, w

def wait(d):
    states=[(1,True),(1,False),(3,False)]
    mat=[]
    for i,(stock,armed) in enumerate(states):
        row=[F(i==j) for j in range(3)]+[F(1)]
        for r in range(2):
            for (s,f),alarm,w in trial(stock,armed,d,r):
                if not alarm:
                    row[states.index((1 if s==2 else s,f))]-=w/2
        mat.append(row)
    for i in range(3):
        mat[i]=[v/mat[i][i] for v in mat[i]]
        for j in range(3):
            if j!=i:
                mat[j]=[v-mat[j][i]*u for v,u in zip(mat[j],mat[i])]
    expected=[row[-1] for row in mat]
    assert min(expected)>0 and max(expected)<=4/(d*d*(1-d))
    return expected

def controls(d):
    for stock,first in product(range(4),range(2)):
        chance=F(0)
        for (s,f),_,w in trial(stock,False,d,first):
            for r in range(2):
                for _,alarm,u in trial(s,f,d,r):
                    if alarm:
                        assert first==r
                        chance+=w*u/2
        assert chance>=d*d*(1-d)/2

def sweep(n):
    hits=Counter()
    for p in range(1<<n):
        for k in range(1,n):
            x=p
            tape=[]
            for i in range(2*n):
                if x.bit_count()+k==n:
                    break
                j=i%n
                tape.append((j,(x>>j)&1))
                x=(x & ~(1<<j)) | (int(i<n)<<j)
            assert x.bit_count()+k==n and len(tape)<=n+k
            hits[len(tape)]+=1
            for j,old in reversed(tape):
                x=(x & ~(1<<j)) | (old<<j)
            assert x==p
    assert max(hits)==2*n-1
    return sum(hits.values())

if __name__=='__main__':
    for i in range(1,20):
        d=F(i,20)
        controls(d)
        t=wait(d)
        if d==F(1,2):
            print('mean waits',t)
    print('wiring/count cases',sum(sweep(n) for n in range(3,13)))
