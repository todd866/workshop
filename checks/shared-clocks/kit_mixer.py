"""Enumerate balanced output tables independently of the parity formula."""
from itertools import combinations, product
from math import gcd, lcm

def tables(n):
    for pos in combinations(range(2*n),n):
        yield tuple(1 if i in pos else -1 for i in range(2*n))

def reads(p,q):
    seen=set()
    i=j=0
    while (i,j) not in seen:
        seen.add((i,j))
        i,j=(i+1)%p,(j+1)%q
    assert (i,j)==(0,0) and len(seen)==lcm(p,q)
    return seen

def score(a,b,x,y):
    return 2*(x*y+(a-x)*(b-y))

def contest(m):
    top=2*m*(m+1)
    count=wins=0
    for a in range(1,2*m+1):
        b=2*m+1-a
        seen=reads(2*a,2*b)
        for u,v in product(tables(a),tables(b)):
            count+=1
            energy=sum((u[i]+v[j])**2 for i,j in seen)//4
            assert energy<=top
            if gcd(a,b)==1:
                assert energy==score(a,b,u[::2].count(1),v[::2].count(1))
            if energy==top:
                wins+=1
                assert sorted((a,b))==[m,m+1]
                assert all(u[i]==v[0]*(-1)**i for i in range(2*a))
                assert all(v[j]==u[0]*(-1)**j for j in range(2*b))
    assert wins==4
    return count

def stable(a,b):
    out=[]
    for x,y in product(range(a+1),range(b+1)):
        w=score(a,b,x,y)
        moves=[score(a,b,i,j)-w for i,j in ((x-1,y),(x+1,y),(x,y-1),(x,y+1))
               if 0<=i<=a and 0<=j<=b]
        assert all(t%2==0 for t in moves)
        if max(moves)<=0:
            out.append((x,y))
    return out

if __name__=='__main__':
    counts=[contest(m) for m in range(1,5)]
    print("tables",counts,sum(counts))
    for m in range(1,65):
        assert stable(m,m+1)==[(0,0),(m,m+1)]
    print("response states",sum((m+1)*(m+2) for m in range(1,65)))
    assert (1,2) in stable(2,4)
    assert len(reads(15,16))==240 and len(reads(16,18))==144
    assert len(reads(15,19))==285
    # An independently chosen fair starting parity defeats fixed alternation in expectation.
    for m in range(1,8):
        u=tuple((-1)**i for i in range(2*m))
        v=tuple((-1)**j for j in range(2*m+2))
        values=[sum(u[i]==v[(j+k)%len(v)] for i,j in reads(len(u),len(v)))
                for k in (0,1)]
        assert values==[2*m*(m+1),0]
