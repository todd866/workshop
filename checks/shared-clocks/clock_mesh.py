"""All connected labelled simple graphs through five nodes. Standard library."""
from itertools import combinations,product
from random import Random

def graphs(n):
    edges=list(combinations(range(n),2))
    for mask in range(1,1<<len(edges)):
        adj=[[] for _ in range(n)]
        for k,(i,j) in enumerate(edges):
            if mask>>k&1:
                adj[i].append(j)
                adj[j].append(i)
        seen={0}
        for _ in range(n):
            seen.update(j for i in tuple(seen) for j in adj[i])
        if len(seen)==n:
            yield adj

def moments(adj,state):
    n=len(adj)
    dist=[1]
    failures=0
    for i,links in enumerate(adj):
        # Eight possible private words, decoded through the actual work port.
        a=state[i]
        ones=0
        for choice in range(8):
            slip=False
            if choice<len(links):
                b=state[links[choice]]
                slip=(a+b-1)**2==0
            failures+=slip
            ones+=a^slip
        dist=[(8-ones)*x+ones*y for x,y in zip(dist+[0],[0]+dist)]
    m=sum(state[i]!=state[j] for i,js in enumerate(adj) for j in js if i<j)
    x=sum(state)
    assert failures==2*m and sum(dist)==8**n
    assert sum(i*w for i,w in enumerate(dist))==x*8**n
    final=sum(i*(n-i)*w for i,w in enumerate(dist))
    assert 8*final+m*8**n<=8*x*(n-x)*8**n

def asynchronous(adj,state,coins,reverse):
    # Each output stays readable by every neighbour until its next calculation.
    out=[[a] for a in state]
    while True:
        ready=[i for i,js in enumerate(adj) if len(out[i])<=len(coins[i])
               and all(len(out[j])>=len(out[i]) for j in js)]
        if not ready:
            assert all(len(x)==len(coins[0])+1 for x in out)
            return out
        i=ready[-1 if reverse else 0]
        k=len(out[i])-1
        slot=coins[i][k]
        a=out[i][-1]
        slip=slot<len(adj[i]) and a!=out[adj[i][slot]][k]
        out[i].append(a if slip else 1-a)
        assert all(abs(len(out[i])-len(out[j]))<=1 for j in adj[i])

if __name__=='__main__':
    rng=Random(71)
    cases=total=0
    for n in range(2,6):
        for adj in graphs(n):
            total+=1
            for state in product(range(2),repeat=n):
                moments(adj,state)
                cases+=1
            state=[rng.randrange(2) for _ in adj]
            coins=[[rng.randrange(8) for _ in range(40)] for _ in adj]
            assert asynchronous(adj,state,coins,False)==asynchronous(adj,state,coins,True)
    print(total,'graphs;',cases,'exact transitions; opposite schedule checks passed')
