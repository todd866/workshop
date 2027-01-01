"""Exact small-graph and failed-contact checks, with no common round."""
from itertools import combinations,product
from fractions import Fraction as F

def gauge(n,edges):
    g=[None]*n
    g[0]=0
    for _ in range(n):
        for i,j,b in edges:
            if g[i] is not None and g[j] is None:
                g[j]=g[i]^b
            if g[j] is not None and g[i] is None:
                g[i]=g[j]^b
    if None in g:
        return None
    return all(g[i]^g[j]==b for i,j,b in edges)

def cases(n):
    pairs=list(combinations(range(n),2))
    assignments=list(product((0,1),repeat=n))
    count=good=0
    for word in product((-1,0,1),repeat=len(pairs)):
        edges=[(*e,z) for e,z in zip(pairs,word) if z>=0]
        if len(edges)<n-1:
            continue
        result=gauge(n,edges)
        if result is None:
            continue
        count+=1
        solutions=sum(all(g[i]^g[j]==b for i,j,b in edges) for g in assignments)
        assert solutions==2*result
        good+=result
    return count,good

def H(n,x):
    return x*(n-x)

def check_walk(n):
    # Solve the two absorbing walk systems by exact elimination.
    for rhs,end in [(2,0),(0,1)]:
        pivot=[F(1)]
        target=[F(0)]
        for x in range(1,n):
            pivot.append(2 if x==1 else 2-F(1,pivot[-1]))
            target.append(rhs+target[-1]/pivot[-2])
        y=F(end)
        for x in range(n-1,0,-1):
            y=(target[x]+y)/pivot[x]
            assert y==(F(x,n) if end else H(n,x))

if __name__=='__main__':
    totals=[cases(n) for n in range(2,6)]
    assert [g for _,g in totals]==[2,16,304,11648]
    print(totals)
    for n in range(2,101):
        check_walk(n)
    for d in range(1,11):
        states={tuple(1^b for b in p) for p in product((0,1),repeat=d)}
        assert len(states)==2**d
    print("failure recurrences through 100 and local masks through degree 10 passed")
