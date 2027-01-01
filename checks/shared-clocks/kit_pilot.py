"""Independent starts, reversible comparison, asynchronous schedules and recruitment."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import gcd, comb, prod
from kit_mixer import tables

def pilot_check():
    starts=0
    for a,b in ((1,2),(2,3),(3,4),(2,5)):
        for left,right in product(tables(a),tables(b)):
            bias=prod(sum(s[::2]) for s in (left,right))
            h=a*b
            totals=[0]*4
            for i,j in product(range(2*a),range(2*b)):
                bits=[left[(i+k)%(2*a)]!=right[(j+k)%(2*b)] for k in range(2*h)]
                for mode,(if_same,if_diff) in enumerate(product((0,1),repeat=2)):
                    flip=if_diff if bits[0] else if_same
                    totals[mode]+=int(not bits[0])+sum(v==flip for v in bits[1:])
                starts+=1
            advantage=F(bias*bias,h)-F(1,2)
            assert [F(t,4*h) for t in totals]==[h,h+advantage,h-advantage,h]
    return starts

def schedules(edges,limit):
    n=max(map(max,edges))+1
    inc=[[e for e,pair in enumerate(edges) if v in pair] for v in range(n)]
    init=((0,)*n,(0,)*len(edges))
    seen={init}
    queue=[init]
    transitions=0
    for sent,used in queue:
        for k,(i,j) in enumerate(edges):
            assert used[k]<=min(sent[i],sent[j])<=max(sent[i],sent[j])<=used[k]+1
        nxt=[]
        for i in range(n):
            if sent[i]<limit and all(sent[i]==used[k] for k in inc[i]):
                t=list(sent)
                t[i]+=1
                nxt.append((tuple(t),used))
        for k,(i,j) in enumerate(edges):
            if used[k]<min(sent[i],sent[j]):
                t=list(used)
                t[k]+=1
                nxt.append((sent,tuple(t)))
        assert bool(nxt)==(min(sent+used)<limit)
        transitions+=len(nxt)
        for y in nxt:
            if y not in seen:
                seen.add(y)
                queue.append(y)
    return len(queue),transitions

def dynamics(widths):
    """Exact probability over independent uniformly balanced initial tables."""
    n=len(widths)
    edges=[(i,i+1) for i in range(n-1)]
    assert all(gcd(widths[i],widths[j])==1 for i,j in edges)
    @cache
    def outcomes(bias,mask):
        nxt=[]
        for e,(i,j) in enumerate(edges):
            if mask>>e&1:
                for v in (i,j):
                    if bias[v]<widths[v]:
                        z=list(bias)
                        z[v]+=2
                        nxt.append((tuple(z),mask|1<<e))
            elif (bias[i]*bias[j])**2>widths[i]*widths[j]:
                nxt.append((bias,mask|1<<e))
        if not nxt:
            return frozenset([(bias,mask)])
        return frozenset().union(*(outcomes(*state) for state in nxt))
    counts=[0]*(1<<len(edges))
    for bias in product(*(range(1,w+1,2) for w in widths)):
        weight=prod(2*comb(w,(w+u)//2)**2 for w,u in zip(widths,bias))
        finals=outcomes(bias,0)
        assert len(finals)==1
        z,mask=next(iter(finals))
        if mask==len(counts)-1:
            assert z==widths
        counts[mask]+=weight
    assert sum(counts)==prod(comb(2*w,w) for w in widths)
    assert outcomes((5,5,1),0)=={(widths,3)}
    assert outcomes((1,1,1),0)=={((1,1,1),0)}
    print("states",outcomes.cache_info().currsize,"masks",counts,
          "full",F(counts[-1],sum(counts)),float(F(counts[-1],sum(counts))))

def volunteer():
    g,c=F(15,22),F(1,2)
    for p,r in product((F(i,60) for i in range(61)),repeat=2):
        sponsor=r*(g-c)/2+(1-r)*(p*(g-c)/2+(1-p)*(g/2-c))
        free=(1-r)*p*g/2
        assert sponsor-free==(11*r-7-4*p*(1-r))/44
    assert F(13,11)-F(1,2)==g

def joint():
    # Simultaneous population bounds use exact arithmetic without iterating
    # nonlinear rational frequencies to exponentially large denominators.
    start=r=F(1,100)
    widths=(15,13,11)
    h=min(a*b for a,b in zip(widths,widths[1:]))
    swaps=sum((a-1)//2 for a in widths)
    floor=start*(1-F(3,2*h))**swaps
    margin=(r*(2*h-1)-1)/(4*h)
    odds=(1-floor)/floor*(1-margin)**3000
    assert floor>F(82,10000) and 1/(1+odds)>F(99,100)
    print("swaps, floor, share lower bound",swaps,float(floor),float(1/(1+odds)))
    tests=0
    for a,b in zip(widths,widths[1:]):
        h=a*b
        for u,v in product(range(1,a+1,2),range(1,b+1,2)):
            g=F((u*v)**2,h)-F(1,2)
            for p in (start,F(1,2),F(99,100)):
                share=r*p+(1-r)*(2*p-p*p)
                donor=F(h,2)+r*(g-F(1,2))/2+(1-r)*(p*(g-F(1,2))/2+(1-p)*(g/2-F(1,2)))
                other=F(h,2)+(1-r)*p*g/2
                mean=p*donor+(1-p)*other
                assert mean==F(h,2)+share*(g-F(1,2))/2
                assert p*donor/mean>=p*(1-F(3,2*h))
                if u==a and v==b:
                    assert other/donor<=1-margin
                if u==v==1:
                    assert donor<other
                tests+=1
    print("joint checks",tests)

if __name__=='__main__':
    print("independent starts",pilot_check())
    for edges in [[(0,1),(1,2)],[(0,1),(1,2),(2,0)],[(0,1),(1,2),(2,3),(3,0)]]:
        print(edges,schedules(edges,6))
    dynamics((15,13,11))
    volunteer()
    joint()
