"""Select exchange schedules by residual dispersion and per-round cost."""
from functools import lru_cache
from itertools import combinations_with_replacement
from fractions import Fraction as F

offsets = range(1,11)
base = (1,)+(0,)*21


@lru_cache(None)
def kernel(s):
    if not s:
        return base
    k,v = s[-1],kernel(s[:-1])
    return tuple(v[i]+v[i-k]+v[(i+k)%22] for i in range(22))


def mass(s):
    return sum(x*x for x in kernel(s))


def tails(s):
    v = sorted(kernel(s),reverse=True)
    return tuple(sum(v[:j]) for j in range(1,22))


def schedules(n):
    return combinations_with_replacement(offsets,n)


def balanced(n):
    return sum(((3**n+i)//22)**2 for i in range(22))


def add(s,k):
    return tuple(sorted(s+(k,)))


def edits(s):
    for k in offsets:
        yield add(s,k)
    for i in range(len(s)):
        r = s[:i]+s[i+1:]
        yield r
        for k in offsets:
            yield add(r,k)


def residual(s):
    return (22*mass(s)-9**len(s))*9**(6-len(s))


target = (1,3,5,7,9)
for n in range(7):
    opt = [s for s in schedules(n) if mass(s)==balanced(n)]
    assert residual(opt[0]) == [11160261,3365793,767637,61965,8505,189,57][n]
    print(n,len(opt),residual(opt[0]))
    if n==5:
        assert opt==[target]
    for s in schedules(n):
        assert sum(kernel(s))==3**n and mass(s)>=balanced(n)
        if n==5 and s!=target:
            t = tails(s)
            assert any(len(r)==5 and mass(r)<mass(s) and
                       all(a<=b for a,b in zip(tails(r),t)) for r in edits(s))


def greedy(s):
    if len(s)==5:
        u = sorted(kernel(s))
        low = [2]*12+[4]*2+[6]*8
        high = [6]*8+[4]*2+[3]*2+[2]*10
        lo = sum(a*b for a,b in zip(u,low))
        hi = sum(a*b for a,b in zip(u,high))
        return {(mass(s),lo<hi,lo<895<=hi):1}
    candidates = [add(s,k) for k in offsets]
    best = min(map(mass,candidates))
    out = {}
    for t in candidates:
        if mass(t)==best:
            for cost,n in greedy(t).items():
                out[cost] = out.get(cost,0)+n
    return out


# All ties allowed. Keep any best edit attainable somewhere in the price interval.
def possible(s,left,right):
    winners = {}
    for r in set(edits(s))|{s}:
        n = len(r)
        assert n<=6
        if n not in winners or residual(r)<residual(winners[n][0]):
            winners[n]=[r]
        elif residual(r)==residual(winners[n][0]):
            winners[n].append(r)
    for n,group in winners.items():
        lo,hi = left,right
        for j,other in winners.items():
            if j==n:
                continue
            cut = F(residual(other[0])-residual(group[0]),n-j)
            if j<n:
                hi=min(hi,cut)
            else:
                lo=max(lo,cut)
        if lo<=hi:
            yield from group


@lru_cache(None)
def walk(s):
    best = list(possible(s,1800,7500))
    if s in best:
        assert best==[s] and s==target
        return 0
    assert s not in best and best and max(map(len,best))<=5, (s,best)
    return 1+max(walk(r) for r in best)


paths = greedy(())
assert sum(paths.values()) == 330
assert sum(c for (m,sep,_),c in paths.items() if not sep) == 130
assert sum(c for (m,_,_),c in paths.items() if m == 2685) == 60
print("append only",paths)

# Alternating placement has a single spatial mode. Every odd offset ties.
def alternating(s):
    return sum((-1)**i*w for i,w in enumerate(kernel(s)))

assert alternating(target) == alternating((1,)*5) == -1
assert mass((1,)*5)>mass(target)
assert walk(()) <= 8
print("max edits",walk(()),walk.cache_info())
