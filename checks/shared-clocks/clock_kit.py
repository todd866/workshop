"""Explore all contact and acceptance choices on two trees, then a triangle."""
def tree(edges,depth):
    m=len(edges)
    ends=sum(([i,j] for i,j in edges),[])
    inc=[[k for k,v in enumerate(ends) if v==i] for i in range(m+1)]
    side=[]
    for k,i in enumerate(ends):
        vs={i}
        for _ in edges:
            for f,(a,b) in enumerate(edges):
                if f!=k//2 and (a in vs or b in vs):
                    vs.update((a,b))
        assert ends[k^1] not in vs
        side.append(vs)
    zero=(0,)*m
    layer={(zero,zero,(0,)*(2*m))}
    total=0
    for step in range(depth+1):
        total+=len(layer)
        new=set()
        for g,j,s in layer:
            assert sum(j)<=sum(g)+(m-1)*sum(s)
            x=[j[k//2]+v for k,v in enumerate(s)]
            for i,slots in enumerate(inc):
                credit=sum(v for v,vs in zip(s,side) if i in vs)
                assert all(x[k]<=g[k//2]+credit for k in slots)
            if step==depth:
                continue
            for e,(a,b) in enumerate(edges):
                grow=all(g[e]==min(g[k//2] for k in inc[i]) for i in (a,b))
                h=list(g)
                h[e]+=grow
                h=tuple(h)
                allowed=[x[k]==min(x[l] for l in inc[ends[k]]) for k in (2*e,2*e+1)]
                new.add((h,j,s))
                for i,ok in enumerate(allowed):
                    if ok:
                        u=list(s)
                        u[2*e+i]+=1
                        new.add((h,j,tuple(u)))
                if all(allowed):
                    v=list(j)
                    v[e]+=1
                    new.add((h,tuple(v),s))
        layer=new
    return total

def triangle(release):
    x=[0]*3
    blocks=[]
    for r in range(10):
        count=0
        for i in [0,0,1,1,2,2]:
            j=(i+1)%3
            if x[i]<1 and x[j]>-1:
                x[i]+=1
                x[j]-=1
                count+=1
            elif release:
                x[i]+=int(x[i]<1)
                x[j]-=int(x[j]>-1)
        assert sum(x)==int(release)
        blocks.append(count)
    return blocks

if __name__=='__main__':
    assert triangle(False)==[4,4,5,4,5,4,5,4,5,4]
    assert triangle(True)==[4]+[6]*9
    for edges in [[(0,1),(1,2),(2,3)],[(0,1),(0,2),(0,3)]]:
        print(edges,tree(edges,7))
