"""Exact renewal comparison for repeated random one-edge repairs."""
from fractions import Fraction as F
from math import comb
from clock_flux import events

def cycle(table,good,d,q):
    # States after a probe, before the next drain. A request empties the stores.
    rows=[]
    for stock in (1,3):
        row=[F(0),F(0)]
        for v,new,_,w in events(stock,0,good,d):
            row[int(new==3)] += w*(1-q*((table>>v)&1))
        rows.append(row)
    (a,b),(c,e)=rows
    det=(1-a)*(1-e)-b*c
    if q==1 and (table>>1)&1:
        return (F(1),F(0))
    if not det:
        return None
    # Starting empty, 001 occurs. Expected subsequent visits to each state.
    start=1-q*((table>>1)&1)
    s=start*(1-e)/det
    t=start*b/det
    return (1+s+t,d*(s+2*t))

def score(table,d,q):
    A=1-(1-d)**2
    U=2*d/(1+d)
    good=cycle(table,True,d,q)
    bad=cycle(table,False,d,q)
    if not bad:
        return (A+2*U)/3
    if not good:
        return A
    g,x=good
    b,y=bad
    return sum(F(comb(5,k),30)*(comb(5,k)*x+(32-comb(5,k))*y)/
               (comb(5,k)*g+(32-comb(5,k))*b) for k in range(1,5))

def wired(table,bits):
    seen={}
    for v in range(8):
        if v==6:
            continue
        out=(table>>v)&1
        if seen.setdefault(v&bits,out)!=out:
            return False
    return True

def veto(bits):
    return sum(1<<v for v in range(8) if v!=6 and v&bits==0)

if __name__=='__main__':
    d,q=F(3,4),F(1,32)
    tables=[t for t in range(256) if not t&64]
    costs={t:min(b.bit_count() for b in range(8) if wired(t,b)) for t in tables}
    gross={t:score(t,d,q) for t in tables}
    net={t:gross[t]-F(costs[t],500) for t in tables}
    assert {t for t in tables if gross[t]==F(15,16)}=={1,3}
    assert max(net,key=net.get)==3 and all(net[3]>net[t] for t in tables if t!=3)
    path=[0,veto(1),veto(3),veto(7),veto(6)]
    assert cycle(21,True,d,q)==(514,F(1923,4))
    assert cycle(21,False,d,q)==(F(115457,513),192)
    assert cycle(17,True,d,q)==(2053,1923)
    assert cycle(17,False,d,q)==(F(115361,417),F(32832,139))
    limit=gross[21]-gross[0]
    assert limit>F(1,500)
    assert all(gross[3]-2*limit>gross[t]-costs[t]*limit for t in tables if t!=3)
    assert path==[0,21,17,1,3]
    assert all(net[a]<net[b] for a,b in zip(path,path[1:]))
    for t in path:
        print(t,costs[t],gross[t],float(net[t]))
    assert score(3,d,F(1))==0
    assert score(21,d,F(1))<score(0,d,F(1))
    for i in range(1,20):
        for j in range(1,20):
            di,qi=F(i,20),F(j,20)
            optimal={t for t in tables if cycle(t,True,di,qi) is None
                     and cycle(t,False,di,qi) is not None}
            assert optimal=={1,3}
    print('128 rules, 361 interior parameter pairs and startup controls passed')
