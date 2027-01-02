"""Certify all strict pure response regions under private cue redraws."""
from verify_transfer_repertoire import F, examples, levels, policies, weight, intercept, mix

pi = {x:weight[x]/sum(weight.values()) for x in levels}


def gains(matrix,s,q):
    mean = sum(pi[x]*s[x] for x in levels)
    u = {x:q*s[x]+(1-q)*mean for x in levels}
    v = {x:intercept(x)+sum(mix(matrix[x,y])*u[y] for y in levels) for x in levels}
    return {x:q*v[x]+(1-q)*pi[x]*sum(v.values()) for x in levels}


def coefficients(matrix,s,sign):
    l,m,r = [gains(matrix,s,q) for q in (F(0),F(1,2),F(1))]
    return {x:tuple(sign[x]*y for y in (l[x],2*m[x]-(l[x]+r[x])/2,r[x])) for x in levels}


def regions(data,l=F(0),r=F(1)):
    if any(max(v)<0 for v in data.values()):
        return
    if all(min(v)>0 for v in data.values()):
        yield l,r,"strict"
        return
    if r-l<=F(1,2**22):
        ambiguous = [v for v in data.values() if min(v)<=0]
        assert len(ambiguous)==1
        a,b,c = ambiguous[0]
        assert a*c<0 and (a<b<c or c<b<a)
        yield l,r,"tie"
        return
    mid = (l+r)/2
    left,right = {},{}
    for x,(a,b,c) in data.items():
        h = (a+2*b+c)/4
        left[x],right[x] = (a,(a+b)/2,h),(h,(b+c)/2,c)
    yield from regions(left,l,mid)
    yield from regions(right,mid,r)


def cutoff(data):
    parts = list(regions(data))
    if not parts:
        return None
    assert all(a[1]==b[0] for a,b in zip(parts,parts[1:]))
    assert any(t=="strict" for _,_,t in parts)
    assert all(t=="strict" for _,_,t in parts[1:-1])
    lo = parts[0][:2] if parts[0][2]=="tie" else (F(0),F(0))
    hi = parts[-1][:2] if parts[-1][2]=="tie" else (F(1),F(1))
    assert lo[1]<hi[0]
    return lo,hi


def compare(data):
    shared = {x:(a,(a+c)/2,c) for x,(a,b,c) in data.items()}
    return cutoff(data),cutoff(shared)


for i,matrix in enumerate(examples):
    found = []
    for rule in policies:
        s = {x:int(x in rule) for x in levels}
        data = coefficients(matrix,s,{x:2*s[x]-1 for x in levels})
        separate,common = compare(data)
        if separate or common:
            found.append(rule)
            print(i,rule,separate,common)
        if i==1 and rule==(2,3):
            assert separate is None
            (l,u),(v,w) = common
            assert F(82327,10**6)<l<u<F(82329,10**6)
            assert F(149802,10**6)<v<w<F(149803,10**6)
            # Correlation of truth gates at fixed q=1/10.
            q = F(1,10)
            crossing = {}
            for x,(a,b,c) in data.items():
                alone = a*(1-q)**2+2*b*q*(1-q)+c*q*q
                together = a*(1-q)+c*q
                assert together>0
                if alone<0:
                    crossing[x] = -alone/(together-alone)
            assert set(crossing)=={3,6}
            assert crossing[3]<F(86290,100000)<crossing[6]<F(86291,100000)
            print("gate correlation",[(x,float(z)) for x,z in crossing.items()])
        elif common or separate:
            assert common and separate and common[1][0]==separate[1][0]==1
    assert len(found)==(4,8)[i]
    s = {x:F(43,100)*int(x==6) for x in levels}
    data = coefficients(matrix,s,dict.fromkeys(levels,1))
    for x in levels:
        results = compare({x:data[x]})
        if i==1 and x==6:
            for item,floor_q in zip(results,(99005,98926)):
                assert item[1][0]==1
                a,b = item[0]
                assert F(floor_q,100000)<a<b<F(floor_q+1,100000)
        else:
            assert results==(None,None)
