"""Expected fee ceilings conditional on the focal stock."""
from fractions import Fraction as F
from itertools import permutations, product
from collections import defaultdict
from verify_transfer_replay import A,B,events,probe
from verify_transfer_reciprocity import row, mass, floor
from verify_transfer_diffusion import stocks


def level(s,x):
    a = sum(s)
    return F((22*x-a)**2,22*mass(s)-a*a)


cases = {level(s,x):(s,x) for s in stocks if min(s)!=max(s) for x in set(s)}
assert (len(cases),min(cases),max(cases))==(884,0,21)
assert sum(min(s)==max(s) for s in stocks)==3


def prior(group):
    dist = {():F(1)}
    for i,j in group:
        nxt = defaultdict(F)
        for p,a,b,_,_ in events[probe[i],probe[j]]:
            for s,q in dist.items():
                nxt[tuple(sorted(s+(a,b)))] += p*q
        dist = nxt
    assert sum(dist.values())==1
    return dist


left,right = prior(A),prior(B)
assert set(left)|set(right)==stocks
weight = defaultdict(F)
numerator = defaultdict(F)
for s in stocks:
    if min(s)==max(s):
        continue
    for x in set(s):
        w = (left[s]+right[s])*s.count(x)/44
        weight[x] += w
        numerator[x] += w*level(s,x)
posterior = {x:numerator[x]/w for x,w in weight.items()}
print("posterior",sorted((x,float(weight[x]/sum(weight.values())),float(z)) for x,z in posterior.items()))
assert sum(numerator.values())==sum(weight.values())

def costs(order,masks):
    avg = extreme = 0
    for i in range(1,6):
        v = row(order[:i],masks[:i])
        t = 3**i
        scale = 9**(5-i)*(45 if i==5 else 1)
        avg += scale*9*(22*mass(v)-t*t)
        extreme += scale*9*(22*v[0]-t)**2
    return avg,extreme


def cap(a,b,z):
    return a+(z-1)*(b-a)/20


assert F(2,5)<min(posterior.values())==posterior[4]
assert max(posterior.values())==posterior[6]<21
assert F(536,1000)<weight[4]/sum(weight.values())<F(537,1000)
assert F(25,1000)<weight[6]/sum(weight.values())<F(26,1000)
limit = cap(5544,0,posterior[6])
assert F(439264,100)<limit<F(439265,100)
critical = (5544-5000)/(5544-limit)
assert F(47248,100000)<critical<F(47249,100000)
count = 0
for order in permutations((1,3,5,7,9)):
    row.cache_clear()
    if [mass(row(order[:i],(0,)*i)) for i in range(1,6)]!=floor:
        continue
    avg,extreme = costs(order,(0,)*5)
    lines = {}
    for masks in product(range(4),repeat=5):
        if not any(masks):
            continue
        d = sum((b&1)+(b>>1) for b in masks)
        u,w = costs(order,masks)
        lines[F(2*(u-avg),45*d),F(2*(w-extreme),45*d)] = masks
    assert min(a for a,b in lines)==5544
    # Endpoint certificates for two affine pieces. Each bound is attained.
    assert (5544,9504) in lines and (5544,0) in lines
    assert min(b for a,b in lines)==0
    assert min(cap(a,b,F(2,5)) for a,b in lines)==cap(5544,9504,F(2,5))
    assert min(cap(a,b,0) for a,b in lines)<0
    count += 1
assert count == 60
ceilings = {x:cap(5544,9504 if z<1 else 0,z) for x,z in posterior.items()}
assert min(ceilings.values())==limit
assert sorted(x for x,c in ceilings.items() if c<5000)==[2,6]
print("fee ceilings",sorted((x,float(c)) for x,c in ceilings.items()))
print("critical accuracy mixture at 5000",float(critical))


def partitions(xs):
    if not xs:
        yield ()
        return
    for tail in partitions(xs[1:]):
        yield ((xs[0],),)+tail
        for i,block in enumerate(tail):
            yield tail[:i]+((xs[0],)+block,)+tail[i+1:]


def pool(block):
    p = sum(weight[x] for x in block)
    z = sum(numerator[x] for x in block)/p
    return p/sum(weight.values()),cap(5544,9504 if z<1 else 0,z)


menus = list(partitions(tuple(range(2,7))))
stable = [m for m in menus if min(pool(b)[1] for b in m)>5000]
def separate(m):
    return 1-sum(pool(b)[0]**2 for b in m)
top = max(stable,key=separate)
print(len(menus),len(stable),max(map(len,stable)),top,float(separate(top)),float(separate(menus[0])))
print([(m,float(min(pool(b)[1] for b in m))) for m in stable if len(m)>=3])

assert len(menus)==len(set(menus))==52 and len(stable)==14
assert sum(len(m)==3 for m in stable)==4 and max(map(len,stable))==3
assert top==((4,),(5,),(2,3,6))
assert sum(separate(m)==separate(top) for m in stable)==1
assert F(52889,100000)<separate(top)<F(52890,100000)
assert F(60827,100000)<separate(menus[0])<F(60828,100000)
ordered = [m for m in stable if all(max(b)-min(b)+1==len(b) for b in m)]
assert max(map(len,ordered))==2
assert ((2,3),(4,5,6)) in ordered
print("stable interval partitions",ordered)
