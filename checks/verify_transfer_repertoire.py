"""All binary trigger sets for the same fourth-round action."""
from itertools import combinations, product
from verify_transfer_frequency import (
    F, dist, weight, posterior, row, mass, floor, permutations, shift, dot, slope, moments, first, second
)

levels = range(2,7)
policies = [s for n in range(6) for s in combinations(levels,n)]


def joint(x,y):
    p = a = b = c = F(0)
    for s,prob in dist.items():
        n = s.count(x)*(s.count(y)-int(x==y))
        if not n:
            continue
        q = prob*n/(22*21)
        h = q/(22*mass(s)-sum(s)**2)
        u,w = 22*x-sum(s),22*y-sum(s)
        p += q
        a += h*u*u
        b += h*w*w
        c += h*u*w
    d,e = -(a+c)/20,-(b+c)/20
    f = (22*p-a-b)/20
    g = -(d+e+f)/19
    return a,b,c,d,e,f,g


stats = {(x,y):joint(x,y) for x,y in product(levels,repeat=2)}


def contract(v,w,j,stats):
    a,b,c,d,e,f,g = stats
    l,r = v[0]+v[j],w[0]+w[j]
    rest = dot(v,w)-v[0]*w[0]-v[j]*w[j]
    return (a*v[0]*w[0]+b*v[j]*w[j]+c*(v[0]*w[j]+v[j]*w[0])
            -d*(v[0]*r+w[0]*l)-e*(v[j]*r+w[j]*l)+f*rest+g*(l*r-rest))


def response(order):
    k,h = order[3:]
    u = row(order[:3],(0,)*3)
    v = [x-y for x,y in zip(u,shift(u,k))]
    s = [int(i==0)-int(i==k) for i in range(22)]
    t = [s[i]+s[i-h]+s[(i+h)%22] for i in range(22)]
    out = {}
    for pair,data in stats.items():
        private = total = 0
        for j in range(1,22):
            m = contract(v,shift(v,j),j,data)
            private -= F(378,5)*m*(s[0]*s[-j]+5*t[0]*t[-j])
            total -= F(378,5)*m*(dot(s,shift(s,j))+5*dot(t,shift(t,j)))
        out[pair] = private,total/22
    return out


def mix(pair):
    a,b = pair
    return (38*a+62*b)/100


def intercept(x):
    z = posterior[x]
    return weight[x]/sum(weight.values())*mix((2500-2772*(21-z)/20,
                                             (5000-12672*(21-z)/20)/22))


def group(x):
    return weight[x]/sum(weight.values())*(5000-12672*(21-posterior[x])/20)/22


examples = [response(first),response(second)]
assert examples[0]!=examples[1]
counts = [0,0]
for order in permutations((1,3,5,7,9)):
    if [mass(row(order[:i],(0,)*i)) for i in range(1,6)]==floor:
        counts[examples.index(response(order))] += 1
assert counts == [30,30]
for order,matrix in zip((first,second),examples):
    m = {k:mix(pair) for k,pair in matrix.items()}
    assert all(matrix[x,y]==matrix[y,x] for x,y in matrix)
    for cue in ((2,),(6,),(2,6),tuple(levels)):
        assert tuple(sum(matrix[x,y][i] for x in cue for y in cue) for i in (0,1))==slope(order,moments(cue,dist))
    q = m.copy()
    for x in levels:
        assert q[x,x]>0
        q = {(i,j):v-q[i,x]*q[x,j]/q[x,x] for (i,j),v in q.items() if min(i,j)>x}
    def pot(s):
        return sum(intercept(x) for x in s)+F(1,2)*sum(m[x,y] for x in s for y in s)
    def welfare(s):
        return 22*(sum(group(x) for x in s)+F(1,2)*sum(matrix[x,y][1] for x in s for y in s))
    for x in levels:
        assert group(x)+F(1,2)*sum(max(0,matrix[x,y][1]) for y in levels)<0
    stable = []
    for s in policies:
        gains = {x:intercept(x)+sum(m[x,y] for y in s) for x in levels}
        assert all(gains.values())
        if tuple(x for x in levels if gains[x]>0)==s:
            stable.append(s)
    common = [(),(6,),(2,3,5,6),tuple(levels)]
    extra = [(2,),(2,6),(2,3,6)] if order==second else []
    assert set(stable)==set(common+extra)
    signs = {x:100*intercept(x)+43*m[x,6] for x in levels}
    assert all(signs.values())
    assert tuple(x for x in levels if signs[x]>0)==(() if order==first else (6,))
    print(order,stable)
    assert all(pot(s)<pot(tuple(levels)) for s in policies[:-1])
    assert all(welfare(s)<0 for s in policies[1:])
    assert pot(tuple(levels))==F(19434,275)
    # With all fourth contacts cancelled, stage 4 repeats stage 3.
    # Compute the per-member welfare directly from the remaining kernel.
    def residual(links):
        return (22*mass(row(links,(0,)*len(links)))-9**len(links))*9**(6-len(links))
    change = residual(order[:3]+order[4:])-residual(order)
    change += F(residual(order[:3])-residual(order[:4]),45)
    assert welfare(tuple(levels))==5000-change==-4504
    print("universal refusal",pot(tuple(levels)),welfare(tuple(levels)))
