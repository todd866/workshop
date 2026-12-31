"""Minimum edits away from a silent counter. Decisions mutate one word at a time."""
from fractions import Fraction as F
from verify_changing_reader import policies, rates, solve

base = F(1261,2197)
price = F(1,1000)

def profile(c,flip):
    r = rates(c)
    p,q,d,m = solve(r,flip,100,edits=True)
    deltas = [(390*i-546*j,k,'split') for k,(i,j) in enumerate(zip(p,q)) for _ in range(6)]
    deltas += [(377*j-559*i,k,'same') for k,(i,j) in enumerate(zip(p,q)) for _ in range(2)]
    deltas.sort(reverse=True)
    return deltas,d,m

for flip in (0,2,5):
    wins = []
    for c in policies:
        if min(rates(c)) == 0:
            continue
        edits = sum(i+j for i,j in c)
        ds,d,m = profile(c,flip)
        credit = 0
        for k,(gain,level,word) in enumerate(ds,1):
            if gain<=0:
                break
            credit += gain
            margin = F(credit,8788*d)/base-price*m
            if margin>0:
                wins.append((edits+k,c,k,margin))
    shortest = min(wins)[0]
    assert shortest == {0:4,2:7,5:13}[flip]
    def strategy(up,down,k):
        if up==0:
            # Start at the bottom. Down or hold cannot reach the top.
            return F(0),F(0)
        ds,d,m = profile(((0,down),(up,0),(0,0)),flip)
        return F(k*next(v for v,l,w in ds if (l,w)==(2,'split')),8788*d),m

    def beats(new,old):
        g,m = strategy(*new)
        j,w = strategy(*old)
        # Test rare and common. The cleared comparison is affine in mean.
        return all(g-j>price*(m-w)*mean for mean in (base+g,base+j))

    target = {0:(2,5,6),2:(2,8,6),5:(1,8,6)}[flip]
    g,m = strategy(*target)
    assert g/base-price*m == max(w[-1] for w in wins)
    routes = {}
    for i in range(1,target[0]+1):
        for j in range(1,target[1]+1):
            for k in range(1,7):
                t = i,j,k
                prev = [(i-1,j,k),(i,j-1,k),(i,j,k-1)]
                options = [routes[s]+[t] for s in prev if s in routes and beats(t,s)]
                if i==1 and beats(t,(0,j,k)):
                    options.append([t])
                if options:
                    routes[t] = max(options,key=len)
    print(flip,shortest,'target',routes.get(target),'first',sorted(s for s in routes if sum(s)==shortest))
    assert routes[target][0] == {0:(1,4,1),2:(1,6,1),5:(1,8,4)}[flip]
    assert any(sum(t)==shortest for t in routes)
    if flip==2:
        assert beats((1,4,2),(0,4,2))
        p,q,d,m = solve((3744,13416,3276,15288),2,100,edits=True)
        assert tuple(F(i,d) for i in p+q) == tuple(F(i,1037238630493) for i in
            [769604550592,210450416184,57183663717,818339528128,179152076664,39747025701])
        # Independent recount of every possible one-entry output change
        # from source-conditioned words, including complementary labels.
        from verify_three_observations import WORDS, law
        for level,(i,j) in enumerate(zip(p,q)):
            for w in WORDS:
                v = tuple(1-b for b in w)
                a,b = (w,v) if sum(w)>=2 else (v,w)
                gain = (law(0)[b]-law(0)[a])*i+(law(468)[b]-law(468)[a])*j
                assert gain == (377*j-559*i if sum(w) in (0,3) else 390*i-546*j)
