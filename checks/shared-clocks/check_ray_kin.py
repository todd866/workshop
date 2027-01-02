"""Exact stationary tests. Standard library Python 3 with assertions."""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from collections import defaultdict

states=(0,1,-1,2,-2,3,-3)
def solve(a):
    n=len(a)
    for j in range(n):
        k=next(i for i in range(j,n) if a[i][j])
        a[j],a[k]=a[k],a[j]
        a[j]=[v/a[j][j] for v in a[j]]
        for i in range(n):
            if i!=j and a[i][j]:
                a[i]=[u-a[i][j]*v for u,v in zip(a[i],a[j])]
    return [row[-1] for row in a]

def rename(x):
    labels={0:0}
    for u in x:
        if u not in labels:
            j=(len(labels)+1)//2
            labels[u],labels[-u]=j,-j
    return tuple(labels[u] for u in x)

@lru_cache(None)
def orbit(x):
    return min(rename(y[i:]+y[:i]) for y in (x,x[::-1]) for i in range(len(x)))

def transitions(x):
    out=[defaultdict(F) for _ in range(3)]
    for i,u in enumerate(x):
        for d in (-1,1):
            j=(i+d)%4
            def replace(v):
                return orbit(x[:j]+(v,)+x[j+1:])
            for v in states:
                out[0][replace(v)]+=F(1,16 if not v else 96)
            out[1][replace(u)]+=F(1,8)
            for h in (-1,1):
                y=x[(i+h)%4]
                bonus=(int(u==y)-int(u==-y)) if u else 0
                w=F(3,2)+F(bonus,2)-F(bool(u),8)
                out[2][replace(u)]+=w/32
                out[2][orbit(x)]+=(2-w)/32
    assert all(sum(row.values())==1 for row in out)
    return out

def stationary(rows,a,s):
    keys=list(rows)
    mat=[[(1-a)*rows[x][0].get(y,0)+a*rows[x][1].get(y,0)
          +s*rows[x][2].get(y,0)-(1+s)*(x==y)
          for x in keys] for y in keys]
    p=solve([row+[F(0)] for row in mat[:-1]]+[[F(1)]*(len(keys)+1)])
    assert min(p)>0 and sum(p)==1
    assert all(sum(u*v for u,v in zip(p,row))==0 for row in mat)
    return sum(b*sum(map(bool,x))/4 for b,x in zip(p,keys))

def main():
    rows={}
    for x in product(states,repeat=4):
        key=orbit(x)
        t=transitions(x)
        assert rows.setdefault(key,t)==t
    print("2401 states grouped into",len(rows),"classes")
    for r in (F(2,3),F(1,5)):
        a=2*r/(1+r*r)
        for n in range(10,102,2):
            c=[(r**i+r**(n-i))/(1+r**n) for i in range(n+1)]
            assert c[0]==c[n]==1
            assert all(2*c[i]==a*(c[i-1]+c[i+1]) for i in range(1,n))
            if r==F(2,3):
                assert c[1]-c[2]>=F(1,5) and c[1]>=r
            else:
                assert c[1]<=F(1,4)
        for s in (F(0),F(1,100000),F(1,10),F(1)):
            p=stationary(rows,a,s)
            print(a,s,float(p))
            if not s:
                assert p==F(1,2)
            elif s==F(1,100000):
                assert (p-F(1,2))*(r-F(1,2))>0
if __name__=="__main__":
    main()
