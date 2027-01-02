"""Selection with several fourth-round refusals, using exact pair moments."""
from verify_transfer_self_stock import (
    F, row, mass, floor, permutations, weight, posterior, stocks, left, right
)
from collections import Counter


def moments(cue,dist):
    p = a = b = F(0)
    for s,probability in dist.items():
        if min(s)==max(s):
            continue
        q = probability/(22*21)
        vals = [22*x-sum(s) for x in s if x in cue]
        n = len(vals)
        v = 22*mass(s)-sum(s)**2
        p += q*n*(n-1)
        a += q*(n-1)*mass(vals)/v
        b += q*(sum(vals)**2-mass(vals))/v
    c = -(a+b)/20
    d = (22*p-2*a)/20
    e = -(2*c+d)/19
    return a,b,c,d,e


def shift(v,k):
    return v[-k:]+v[:-k]


def dot(v,w):
    return sum(x*y for x,y in zip(v,w))


def both(v,w,j,stats):
    a,b,c,d,e = stats
    diag = v[0]*w[0]+v[j]*w[j]
    cross = v[0]*w[j]+v[j]*w[0]
    rest = dot(v,w)-diag
    return a*diag+b*cross+(e-2*c)*(diag+cross)+(d-e)*rest


def slope(order,stats):
    k,h = order[3:]
    u = row(order[:3],(0,)*3)
    v = [x-y for x,y in zip(u,shift(u,k))]
    s = [int(i==0)-int(i==k) for i in range(22)]
    t = [s[i]+s[i-h]+s[(i+h)%22] for i in range(22)]
    personal = group = 0
    for j in range(1,22):
        m = both(v,shift(v,j),j,stats)
        personal -= F(378,5)*m*(s[0]*s[-j]+5*t[0]*t[-j])
        group -= F(378,5)*m*(dot(s,shift(s,j))+5*dot(t,shift(t,j)))
    return personal,group/22


dist = {s:(left[s]+right[s])/(2*sum(weight.values())) for s in stocks if min(s)!=max(s)}
assert sum(dist.values())==1
first = (1,3,7,5,9)
second = (1,3,7,9,5)
for cue in ((2,6),(6,),(2,)):
    stats = moments(cue,dist)
    cut = {}
    prob = {x:w/sum(weight.values()) for x,w in weight.items()}
    v = sum(prob[x]*(2500-2772*(21-posterior[x])/20) for x in cue)
    g = sum(prob[x]*(5000-12672*(21-posterior[x])/20) for x in cue)/22
    results = Counter()
    for order in permutations((1,3,5,7,9)):
        if [mass(row(order[:i],(0,)*i)) for i in range(1,6)]!=floor:
            continue
        a,b = slope(order,stats)
        assert a>0 and b>0 and g+b<0
        assert 0<v/(v-g)<(v+a)/(v+a-g-b)<1
        cut[order] = -(38*v+62*g)/(38*a+62*b)
        key=(a,b)
        if key not in results:
            print(order,float(v/(v-g)),float((v+a)/(v+a-g-b)),float(-((38*v+62*g)/(38*a+62*b))))
        results[key] += 1
    assert sorted(results.values())==[30,30]
    print(cue,float(v),float(g),list(results.values()))
    if cue==(6,):
        assert F(4760,10000)<cut[first]<F(4761,10000)
        assert F(3816,10000)<cut[second]<F(3817,10000)
        assert cut[second]<F(43,100)<cut[first]
    else:
        assert cut[first]>1>cut[second]>0


# Independent forward check on a synthetic stock multiset. Only two
# members can trigger, so enumerate every placement of the other six.
def loss(order,x,skip):
    y = [22*u-sum(x) for u in x]
    var = 22*mass(x)-sum(x)**2
    local = group = 0
    for i,k in enumerate(order,1):
        out = y.copy()
        for j in range(22):
            h = (j+k)%22
            if i==4 and j in skip:
                out[j] += y[j]
                out[h] += y[h]
            else:
                out[j] += y[h]
                out[h] += y[j]
        y = out
        assert sum(y)==0
        scale = F(21*9**(6-i),var*(45 if i<5 else 1))
        local += scale*y[0]**2
        group += scale*mass(y)/22
    return local,group


fixture = (3,)*20+(6,6)
for order in (first,second):
    interaction = [0,0]
    for j in range(1,22):
        x = [6 if i in (0,j) else 3 for i in range(22)]
        for skip,sign in [((),-1),((0,),1),((j,),1),((0,j),-1)]:
            for i,y in enumerate(loss(order,x,skip)):
                interaction[i] += sign*y/(11*21)
    assert tuple(interaction)==slope(order,moments((6,),{fixture:F(1)}))
print("forward cross-check passed")
