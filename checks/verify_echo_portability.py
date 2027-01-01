"""Transfer one binary receiver across both experiment and period."""
from itertools import product
from statistics import mean
import sys

from verify_echo_latch import Q, SHA, SUPP, Path, ZipFile, sha256, read, trace

PERIODS = (48,96,192)
RULES = list(product((Q(1,2),Q(3,4),Q(7,8),Q(15,16)),(-1,1)))


def levels(y):
    m = len(y)//2
    return mean(y[:m]),mean(y[m:])


def centre(y,q):
    m = len(y)//2
    return mean(q**i for i in range(m))


def moments(y,base,q,sign,c):
    m = len(y)//2
    first = second = Q(0)
    for i,a in enumerate(y):
        t = q**(i%m)
        s = 1 if i<m else sign
        first += s*(a-base[i//m])*(c-t)
        second += t*(c-1)**2+(1-t)*c*c
    return first/len(y),second/len(y)


def gain(term,w):
    x,d = term
    return 2*x*w-d*w*w


def fit(train,robust):
    base = tuple(map(mean,zip(*map(levels,train))))
    candidates = []
    for q,sign in RULES:
        c = mean(centre(y,q) for y in train)
        terms = [moments(y,base,q,sign,c) for y in train]
        x,d = map(mean,zip(*terms))
        weights = [Q(0),x/d]
        if robust:
            (a,b),(u,v) = terms
            weights.extend([a/b,u/v])
            if b!=v:
                weights.append(2*(a-u)/(b-v))
        for w in weights:
            value = (min if robust else mean)(gain(t,w) for t in terms)
            candidates.append((value,w,q,sign,base,c))
    return max(candidates,key=lambda row:row[0])


def score(model,y,recenter):
    _,w,q,sign,base,c = model
    if recenter:
        c = centre(y,q)
    value = gain(moments(y,base,q,sign,c),w)
    direct = Q(0)
    m = len(y)//2
    for i,a in enumerate(y):
        t = q**(i%m)
        b = a-base[i//m]
        z = w if i<m else sign*w
        direct += b*b - t*(b-z*(c-1))**2 - (1-t)*(b-z*c)**2
    assert value == direct/len(y)
    return value


def observations(fig,supp):
    assert sha256(Path(fig).read_bytes()).hexdigest()==SHA
    assert sha256(Path(supp).read_bytes()).hexdigest()==SUPP
    with ZipFile(fig) as z:
        fields = read(z,'Data.Figure.2a.txt')
    with ZipFile(supp) as z:
        series = [r for key in ('a-c','d-f') for r in
                  read(z,'Data.Figure.2.Supplement.2'+key+'.txt')]
    data = {}
    for e,p in product(('11','47'),PERIODS):
        arm = [trace(f,series) for f in fields if f['Experiment']==e
               and int(f['Switch.Period'])==p]
        for j in range(4):
            data[e,p,j] = list(map(mean,zip(*(a[j] for a in arm))))
    return data


def check(fig,supp):
    data = observations(fig,supp)
    def vect(z):
        a,b,d=z
        return b+d-2*a,2*d-a-b
    vs={(e,j):(vect(y[:3]),vect(y[3:])) for (e,p,j),y in data.items() if p==48}
    ids = [('11',0),('11',2),('47',3)]
    for i in range(3):
        (a,b),(c,d)=vs[ids[i]],vs[ids[(i+1)%3]]
        vals=[x*w-y*z for x,y,z,w in product(a,b,c,d)]
        print('determinant lower bound',float(min(vals)))
        assert min(vals)>0
    direction = (0,-6,6,-2,1,1)
    limits = [2*sum(x*y for x,y in zip(direction,data[e,48,j]))/78 for e,j in vs]
    assert Q(5862,10**6)<min(limits)<Q(5863,10**6)
    for e,j in vs:
        y = data[e,48,j]
        r = [x-levels(y)[i//3] for i,x in enumerate(y)]
        assert sum((x-Q(w,200))**2 for x,w in zip(r,direction))<sum(x*x for x in r)
    print('common step limit',float(min(limits)))
    for p in PERIODS:
        for robust in (False,True):
            records = []
            for src,dst in [('11','47'),('47','11')]:
                for j in range(4):
                    train = [data[src,t,j] for t in PERIODS if t!=p]
                    model = fit(train,robust)
                    y = data[dst,p,j]
                    records.append((model[1],score(model,y,False),score(model,y,True)))
            scores = list(zip(*records))[1:]
            assert all(sum(v)<0 for v in scores)
            assert tuple(sum(t>0 for t in v) for v in scores)=={
                48:((0,0),(1,1)),96:((5,1),(2,0)),192:((3,3),(3,3))}[p][robust]
            print(p,robust,sum(w==0 for w,_,_ in records),
                  [(sum(t>0 for t in v),round(float(mean(v)),5)) for v in list(zip(*records))[1:]])


if __name__ == '__main__':
    check(*sys.argv[1:])
