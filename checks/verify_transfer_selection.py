"""Exact competition between inherited policies under a price for liquidity."""
from fractions import Fraction as Q
from itertools import product
from verify_transfer_turnover import kernels, evaluate, nodes
from verify_transfer_network import returns

size = [1,9,9]+[k for k in range(2,9) for _ in range(2)]
names = ['1']+[str(k)+('R' if i%2 else 'L') for i,k in enumerate(size) if i]


def label(g):
    return '/'.join(names[i] for i in g)


def nearby(g):
    for axis in (0,1):
        i = g[axis]
        for j in range(17):
            if i==j:
                continue
            if size[i]==size[j] or (abs(size[i]-size[j])==1 and
                                    (min(size[i],size[j])==1 or i%2==j%2)):
                yield (j,g[1]) if axis==0 else (g[0],j)


def check():
    assert all(sum(returns(g))==54 for g in nodes)
    rows = kernels()
    pool = list(product(range(17),repeat=2))
    stats = {g:evaluate(rows[g[0]],rows[g[1]],Q(1,100),size[g[0]],size[g[1]]) for g in pool}
    def cost(g,x):
        return stats[g][3]+x*stats[g][4]
    # Intersect all pairwise half lines. Each rule's winning set is an interval.
    def interval(g,rivals):
        a,b = stats[g][3:]
        lo,hi = Q(0),None
        for h in rivals:
            c,d = stats[h][3:]
            if b==d and a>c:
                break
            if b<d:
                lo = max(lo,(a-c)/(d-b))
            if b>d:
                cut = (c-a)/(b-d)
                hi = cut if hi is None else min(hi,cut)
            if hi is not None and lo>hi:
                break
        else:
            return lo,hi
    winners = {g:interval(g,pool) for g in pool}
    local = {g:interval(g,nearby(g)) for g in pool}
    assert local == winners
    winning = sorted((reg[0],g) for g,reg in winners.items() if reg)
    assert [label(g) for _,g in winning]==[str(i)+"L/1" for i in range(9,1,-1)]+["1/1"]
    assert all(winners[g][1]==cut for (_,g),(cut,h) in zip(winning,winning[1:]))
    assert all(g in set(nearby(h)) for g in pool for h in nearby(g))
    assert all(stats[g][3]>stats[0,0][3] for g in pool if g[0]==g[1] and g!=(0,0))
    x = Q(1,10)
    fit = {g:9-cost(g,x) for g in pool}
    best,second = sorted(pool,key=fit.get,reverse=True)[:2]
    assert min(fit.values())>0 and label(best)=="8L/1"
    gap = fit[best]-fit[second]
    assert gap > 0 and fit[best]/(10**5*gap) < Q(11,1000)
    assert all(any(h in set(nearby(g)) and sum(size[i] for i in h)<sum(size[i] for i in g) for h in pool) for g in pool if g!=(0,0))
    print("winner, nearest rival, gap",float(fit[best]),label(second),float(gap))
    print("outside bound at 1e-5",float(fit[best]/(10**5*gap)))
    print("saving over best blind",float(fit[best]-fit[0,0]))
    for g,region in winners.items():
        if region:
            print(label(g),*(float(x) if x is not None else None for x in region))
    for x in (Q(0), Q(1,10), Q(1,2), Q(1), Q(2)):
        def better(g):
            return [h for h in nearby(g) if cost(h,x)<cost(g,x)]
        reach = {(0,0)}
        while True:
            new = reach | {h for g in reach for h in better(g)}
            if new == reach:
                break
            reach = new
        print(x,"global",label(min(pool,key=lambda g:cost(g,x))),"reachable peaks",
              [label(g) for g in sorted(reach) if not better(g)])


if __name__ == "__main__":
    check()
