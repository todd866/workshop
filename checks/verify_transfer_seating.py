"""Exact site payoffs for refusal initiators at fixed positions."""
from itertools import combinations
from verify_transfer_frequency import (F,row,mass,shift,dot,both,moments,dist,
                                       weight,posterior,first,second)
from verify_transfer_founders import coefficients,founder,examples


def effects(order,cue,q):
    k,h = order[3:]
    p = sum(weight[x] for x in cue)/sum(weight.values())
    z = 1+q*(sum(weight[x]*posterior[x] for x in cue)/sum(weight[x] for x in cue)-1)
    a = row(order[:3],(0,)*3)
    v = [x-y for x,y in zip(a,shift(a,k))]
    s = [int(i==0)-int(i==k) for i in range(22)]
    t = [s[i]+s[i-h]+s[(i+h)%22] for i in range(22)]
    single = [2500*p*abs(b) for b in s]
    for n,d in [(4,s),(5,t)]:
        for i,b in enumerate(d):
            if not b:
                continue
            base = shift(row(order[:n],(0,)*n),i)
            changed = [x+b*y for x,y in zip(base,v)]
            avg = 22*(mass(changed)-mass(base))
            extreme = (22*changed[0]-3**n)**2-(22*base[0]-3**n)**2
            single[i] -= p*(F(1,5) if n==4 else 1)*9*(avg+(z-1)*(extreme-avg)/20)
    true = moments(cue,dist)
    any_pair = moments(tuple(range(2,7)),dist)
    stats = [q*x+(1-q)*p*p*y for x,y in zip(true,any_pair)]
    pair = {}
    for j in range(1,22):
        m = both(v,shift(v,j),j,stats)
        pair[j] = [-F(378,5)*m*(s[i]*s[i-j]+5*t[i]*t[i-j]) for i in range(22)]
    return single,pair


def gain(single,pair,sites):
    out = [sum(single[i-j] for j in sites) for i in range(22)]
    for j in sites:
        for l in sites:
            if j<l:
                out = [u+pair[l-j][i-j] for i,u in enumerate(out)]
    return (38*sum(out[j] for j in sites)/len(sites)+62*sum(out)/22)/100


for order,matrix in zip((first,second),examples):
    for cue,q in [((2,3),F(1,10)),((6,),F(1)),((2,6),F(1)),(tuple(range(2,7)),F(1))]:
        single,pair = effects(order,cue,q)
        pay = coefficients(matrix,cue,q)
        assert gain(single,pair,[0])==pay[0]
        scores = [gain(single,pair,[0,j]) for j in range(1,12)]
        assert (2*sum(scores)-scores[-1])/21==founder(pay,2)
        assert gain(single,pair,range(22))==founder(pay,22)
        # Bound each founder's private score from the six possible
        # incident sources, and charge half of each positive pair effect.
        k,h = order[3:]
        neighbours = sorted({(-j)%22 for j in (0,k,h,-h,k+h,k-h)}-{0})
        def local(sites):
            return (sum(single[-j] for j in sites)+
                    sum(pair[l-j][-j] for j,l in combinations(sites,2)))
        upper = max(local((0,)+subset) for n in range(len(neighbours)+1)
                    for subset in combinations(neighbours,n))
        extra = sum(max(0,sum(v)) for v in pair.values())/2
        bound = (38*upper+62*(sum(single)+extra)/22)/100
        if cue==(2,3):
            assert sum(single)+extra<0
            assert bound<-81
        assert max(scores)<0
        print("upper",order,cue,float(bound),float(max(scores)))
