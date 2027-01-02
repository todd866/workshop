"""Private gain from optimally choosing refusals given an initial stock cue."""
from verify_transfer_self_stock import (
    F, row, mass, costs, cap, weight, posterior, menus, floor,
    product, permutations,
)



def gains(order):
    avg,extreme = costs(order,(0,)*5)
    lines = {}
    for masks in product(range(4),repeat=5):
        d = sum((b&1)+(b>>1) for b in masks)
        u,w = costs(order,masks)
        a,b = 112500*d-u+avg,112500*d-w+extreme
        lines.setdefault((a,b),[]).append(masks)
    return lines


def best(lines,z):
    v = max(cap(a,b,z) for a,b in lines)
    return v/45,tuple(m for (a,b),ms in lines.items() if cap(a,b,z)==v for m in ms)



def total(order,masks):
    # Forward propagation of all basis vectors. Focal member zero.
    rows = [[int(i==j) for i in range(22)] for j in range(22)]
    avg = extreme = 0
    for i,(k,mask) in enumerate(zip(order,masks),1):
        out = [[a+b+c for a,b,c in zip(rows[j],rows[j-k],rows[(j+k)%22])]
               for j in range(22)]
        for bit,j in [(1,k),(2,-k)]:
            if mask & bit:
                for l in range(22):
                    delta = rows[0][l]-rows[j][l]
                    out[0][l] += delta
                    out[j][l] -= delta
        rows = out
        assert all(sum(r)==3**i for r in rows)
        assert all(sum(r)==3**i for r in zip(*rows))
        scale = 9**(6-i)*(45 if i==5 else 1)
        avg += scale*sum(22*mass(r)-9**i for r in rows)
        extreme += scale*sum((22*r[0]-3**i)**2 for r in rows)
    assert tuple(rows[0]) == tuple(row(order,masks))
    return avg,extreme


prob = {x:p/sum(weight.values()) for x,p in weight.items()}
refuse = ((0,0,0,1,0),(0,0,0,2,0))
share = ((0,)*5,)
def focal(z):
    return 2500-2772*(21-z)/20


def collective(z):
    return 5000-12672*(21-z)/20


def mix(v,g,r):
    return (1-r)*v+r*g/22


def crossing(v,g):
    return v/(v-g/22)


edge = {x:crossing(focal(posterior[x]),collective(posterior[x])) for x in (2,6)}
count = 0
for order in permutations((1,3,5,7,9)):
    row.cache_clear()
    if [mass(row(order[:i],(0,)*i)) for i in range(1,6)]!=floor:
        continue
    lines = gains(order)
    opt = {x:best(lines,z) for x,z in posterior.items()}
    assert all(ms==(refuse if x in (2,6) else share) for x,(v,ms) in opt.items())
    private = sum(prob[x]*v for x,(v,_) in opt.items())
    base = total(order,share[0])
    count += 1
    for (a,b),plans in lines.items():
        for masks in plans:
            if not any(masks):
                continue
            d = sum((x&1)+(x>>1) for x in masks)
            u,w = total(order,masks)
            if masks in refuse:
                assert (a,b)==(-272*45,2500*45)
                assert (u-base[0],w-base[1])==(570240,0)
            for x,z in posterior.items():
                v = cap(a,b,z)/45
                g = 5000*d-cap(u-base[0],w-base[1],z)/45
                assert g<0
                # At r=0 the optima were checked above. At r=1 all
                # refusals lose. Check also the kink of the candidate.
                if x in edge:
                    assert mix(v,g,edge[x])<=0
assert count==60
private = sum(prob[x]*focal(posterior[x]) for x in edge)
social = sum(prob[x]*collective(posterior[x]) for x in edge)
bundle = crossing(private,social)
assert F(13415,1000)<private<F(13416,1000)
assert F(-724846,1000)<social<F(-724845,1000)
assert 0<edge[2]<bundle<edge[6]<1
assert F(56998,100000)<edge[6]<F(56999,100000)
print("private, total, two, bundle, six",*[float(t) for t in (private,social,edge[2],bundle,edge[6])])


def value(menu,r):
    return sum(max(0,sum(prob[x]*mix(focal(posterior[x]),collective(posterior[x]),r)
                         for x in block)) for block in menu)


binary = [m for m in menus if len(m)==2]
assert len(binary)==15
for r in (F(0),F(1,2)):
    winner = max(binary,key=lambda m:value(m,r))
    assert value(winner,r)==sum(max(0,prob[x]*mix(focal(z),collective(z),r))
                                for x,z in posterior.items())
    assert sum(value(m,r)==value(winner,r) for m in binary)==1
    print("pool share, best binary code, advantage",r,winner,float(value(winner,r)))
