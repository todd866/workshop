"""Reversible signed distances and asynchronous implementations at fixed output."""
from fractions import Fraction as F
from itertools import product
from math import prod

def legal(x,ports):
    return all(max(x[k] for k in p)-min(x[k] for k in p)<=1 for p in ports)

def graph(ports,edges,s,cap):
    start=(0,)*(2*len(edges))
    queue=[start]
    dist={start:0}
    for x in queue:
        for i,(u,v) in enumerate(edges):
            a,b=2*i,2*i+1
            choices=[(a,),(b,)]
            if (s[u]+x[a]-s[v]-x[b])%2==0:
                choices.append((a,b))
            for ks in choices:
                for sign in (-1,1):
                    y=list(x)
                    for k in ks:
                        y[k]+=sign
                    y=tuple(y)
                    if y in dist or any(abs(y[k])>cap for k in ks):
                        continue
                    if legal(y,ports):
                        queue.append(y)
                        dist[y]=dist[x]+1
    return dist

def policy(ports,edges,s,z,d,target,cost):
    start=(0,)*(2*len(edges))
    queue=[start]
    used={start:0}
    for x in queue:
        live=False
        for i,(u,v) in enumerate(edges):
            a,b=2*i,2*i+1
            available=[k for k in (a,b) if x[k]!=target[k]]
            if z[u]!=z[v] or len(available)<2:
                choices=[(k,) for k in available]
            elif (s[u]+x[a]-s[v]-x[b])%2:
                assert x[a]==x[b]==0
                choices=[(a if s[u] else b,)]
            else:
                choices=[(a,b)]
            for ks in choices:
                y=list(x)
                for k in ks:
                    y[k]+=z[edges[i][k%2]]
                y=tuple(y)
                if not legal(y,ports):
                    continue
                live=True
                if y not in used:
                    queue.append(y)
                    used[y]=used[x]+1
                assert used[y]==used[x]+1
        assert live==(x!=target)
    assert used[target]==cost
    return len(queue)

def check(edges,depth):
    n=max(max(e) for e in edges)+1
    ports=[[2*i+j for i,e in enumerate(edges) for j,u in enumerate(e) if u==v]
           for v in range(n)]
    counts=[0]*3
    for s in product(range(2),repeat=n):
        dist=graph(ports,edges,s,depth)
        counts[0]+=len(dist)
        for d in range(1,depth+1):
            tax=[d-(s[u]^s[v]) for u,v in edges]
            baseline=2*d*len(edges)-sum(tax)
            mass=F(0)
            for z in product((-1,1),repeat=n):
                t=tuple(d*z[v] for e in edges for v in e)
                cost=baseline+sum(k for k,(u,v) in zip(tax,edges) if z[u]!=z[v])
                assert dist[t]==cost
                counts[1]+=1
                counts[2]+=policy(ports,edges,s,z,d,t,cost)
                mass+=F(1,2)**(cost-baseline)
            tree=prod(1+F(1,2)**k for k in tax[:n-1])
            assert mass<=2*tree
            if len(edges)==n-1:
                assert mass==2*tree
    print(edges,counts,flush=True)

if __name__=='__main__':
    # The first n-1 edges form a spanning tree in each example.
    check([(0,1),(1,2)],4)
    check([(0,1),(1,2),(2,0)],3)
    check([(0,1),(0,2),(0,3)],3)
    check([(0,1),(1,2),(2,3),(3,0)],2)
    assert (1+F(1,256))**255>2>(1+F(1,512))**255
