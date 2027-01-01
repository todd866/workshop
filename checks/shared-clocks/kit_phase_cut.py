"""Check reversible graph distances, staggered construction and parity costs."""
from collections import deque
from itertools import product

def legal(x,ports):
    return all(max(x[k] for k in a)-min(x[k] for k in a)<=1 for a in ports)

def distances(ports,bad,cap):
    start=(0,)*(2*len(bad))
    q=deque([start])
    dist={start:0}
    while q:
        x=q.popleft()
        for i,bit in enumerate(bad):
            a,b=2*i,2*i+1
            moves=[(a,),(b,)]
            if (x[a]^x[b])%2==bit:
                moves.append((a,b))
            for ks in moves:
                for sign in (-1,1):
                    y=list(x)
                    for k in ks:
                        y[k]+=sign
                    y=tuple(y)
                    if min(y)<0 or max(y)>cap or y in dist:
                        continue
                    if legal(y,ports):
                        dist[y]=dist[x]+1
                        q.append(y)
    return dist

def construct(edges,ports,bad,r):
    events=[]
    for i,(u,v) in enumerate(edges):
        a,b=2*i,2*i+1
        if (r[u],u)<(r[v],v):
            a,b,u,v=b,a,v,u
        if bad[i] and r[u]:
            events.append((1,0,-u,(a,)))
            for k in range(2,r[u]+1):
                events.append((k,0,-u,(a,b) if k-1<=r[v] else (a,)))
            if r[u]==r[v]:
                events.append((r[u]+1,0,-u,(b,)))
        else:
            for k in range(1,r[u]+1):
                events.append((k,1,0,(a,b) if k<=r[v] else (a,)))
    # Order leaders by decreasing (target, vertex), then aligned edges.
    x=[0]*(2*len(edges))
    for k,stage,neg,ks in sorted(events,key=lambda e:(e[0],e[1],-r[-e[2]],e[2])):
        if len(ks)==2:
            a,b=ks
            assert (x[a]^x[b])%2==bad[a//2]
        for j in ks:
            x[j]+=1
        assert legal(x,ports)
    assert all(x[k]==r[v] for v,p in enumerate(ports) for k in p)
    return len(events)

def check(edges,limit):
    n=max(max(e) for e in edges)+1
    ports=[[2*i+j for i,e in enumerate(edges) for j,u in enumerate(e) if u==v]
           for v in range(n)]
    cases=states=0
    for bad in product(range(2),repeat=len(edges)):
        dist=distances(ports,bad,limit+1)
        states+=len(dist)
        frustration=min(sum((s[u]^s[v])!=b for (u,v),b in zip(edges,bad))
                        for s in product(range(2),repeat=n))
        best=10**6
        for r in product(range(limit+1),repeat=n):
            end=tuple(r[v] for e in edges for v in e)
            price=sum(max(r[u],r[v])+int(b and r[u]==r[v]>0)
                      for (u,v),b in zip(edges,bad))
            assert dist[end]==price==construct(edges,ports,bad,r)
            if min(r)>0:
                best=min(best,2*price-sum(end))
            cases+=1
        assert best==sum(bad)+frustration
    print(edges,cases,states,flush=True)

if __name__=='__main__':
    check([(0,1),(1,2),(2,0)],4)
    check([(0,1),(1,2),(2,3),(3,0)],2)
    check([(0,1),(0,2),(0,3)],3)

def local(edges,d):
    n=max(max(e) for e in edges)+1
    ports=[[2*i+j for i,e in enumerate(edges) for j,u in enumerate(e) if u==v]
           for v in range(n)]
    count=0
    for s in product(range(2),repeat=n):
        target=tuple(d+s[v] for e in edges for v in e)
        start=(0,)*len(target)
        queue=[start]
        seen={start}
        for x in queue:
            live=False
            for i,(u,v) in enumerate(edges):
                a,b=2*i,2*i+1
                p,q=(x[a]+s[u])%2,(x[b]+s[v])%2
                if p!=q:
                    assert x[a]==x[b]==0
                else:
                    assert x[a]-s[u]==x[b]-s[v]
                y=list(x)
                y[a]+=int(p==q or p==1)
                y[b]+=int(p==q or q==1)
                y=tuple(y)
                if y[a]>target[a] or y[b]>target[b] or not legal(y,ports):
                    continue
                live=True
                if y not in seen:
                    seen.add(y)
                    queue.append(y)
            assert live==(x!=target)
        count+=len(seen)
    print("local",edges,d,count,flush=True)

if __name__=='__main__':
    local([(0,1),(1,2),(2,0)],5)
    local([(0,1),(1,2),(2,3),(3,0)],4)
    local([(0,1),(0,2),(0,3)],4)
    local([(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)],3)
