"""Exact combinatorics of phase repair and delayed selection. Python 3."""
from itertools import product
from math import gcd
from fractions import Fraction as F

N=12
edges=[(i,(i+h)%N) for i in range(N) for h in (1,2)]
def shift(i,k):
    sign=1 if i%4<2 else -1
    def move(j):
        return int(j==k)-int(j==(k+2)%N)
    return sign*(move((i+2)%N)-move(i))

def geometry():
    for k in range(N):
        moved={i for i in range(N) if shift(i,k)}
        assert moved=={(k-2)%N,k,(k+2)%N}
        affected=[(i,j) for i,j in edges if {i,j}&moved]
        assert len(affected)==10
        assert all(shift(i,k)!=shift(j,k) for i,j in affected)
    for i,j in edges:
        assert sum(shift(i,k)!=shift(j,k) for k in range(N))==(
            6 if (j-i)%N==1 else 4)
    for u,v in product(range(100,103),repeat=2):
        if u==v:
            continue
        q=u//gcd(u,v)
        assert (q//50+1)*((1000+q-1)//q)<=40
    # Sum the conditional union bound over the actual subsets of mutations.
    success=F(0)
    for mask in product((0,1),repeat=N):
        touched=sum(any(mask[k] and shift(i,k)!=shift(j,k) for k in range(N))
                    for i,j in edges)
        if touched==len(edges):
            success+=F(2**sum(mask),3**N)*F(13,25)
    print("subset lower bound",success,float(success))
    assert success>F(7,20)

def copies():
    assignments=list(product(range(3),repeat=6))
    neighbors={}
    for g in assignments:
        neighbors[g]=[g[:i]+(g[(i+d)%6],)+g[i+1:]
                      for i in range(6) for d in (-1,1)]
    ways={g:int(len(set(g))==1) for g in assignments}
    for t in range(1,49):
        ways={g:sum(ways[h] for h in neighbors[g]) for g in assignments}
        if t in (1,4,5,12,24,48):
            prob=F(min(ways.values()),12**t)
            print(t,prob,float(prob),min(ways,key=ways.get))
    assert prob>F(4,5)
    # At every microstep choose one of 24 equally likely actions per target.
    # 9 copies from each neighbour and 2 resets to each speed.
    ways={g:int(len(set(g))==1) for g in assignments}
    reset={g:[g[:i]+(v,)+g[i+1:] for i in range(6) for v in range(3)]
           for g in assignments}
    for t in range(1,49):
        ways={g:9*sum(ways[h] for h in neighbors[g])
                +2*sum(ways[h] for h in reset[g]) for g in assignments}
        if t in (4,12,24,48):
            lo,hi=F(min(ways.values()),144**t),F(max(ways.values()),144**t)
            print("noisy",t,float(lo),float(hi),float(lo*F(6202768,13286025)))
    assert lo>F(17,100) and hi<F(173,1000)
    assert lo*F(6202768,13286025)>F(79,1000)
    assert F(921,1000)**56<F(1,100)
    assert F(79,89)*(1-F(911,1000)**50)>F(87,100)
if __name__=="__main__":
    geometry()
    copies()
