"""Individual precommitments on the selected ring, in exact path counts."""
from functools import lru_cache
from itertools import permutations, product


@lru_cache(None)
def row(order, refusals):
    # Work backwards from the terminal stock of member zero.
    v = [1]+[0]*21
    for k,mask in reversed(list(zip(order,refusals))):
        u = [v[i]+v[i-k]+v[(i+k)%22] for i in range(22)]
        for bit,j in [(1,k),(2,-k)]:
            if mask & bit:
                u[0] += v[0]-v[j]
                u[j] += v[j]-v[0]
        v = u
    return v


def mass(v):
    return sum(x*x for x in v)


# Prefix minima follow from the same balanced-count bound as TransferGradient.
floor = [3,9,37,303,2685]
counts = [0,0,0]
assert floor == [sum(((3**i+j)//22)**2 for j in range(22)) for i in range(1,6)]
for order in permutations((1,3,5,7,9)):
    row.cache_clear()
    assert row(order,(0,)*5) == [11]*11+[12]+[11]*10
    base = [mass(row(order[:i],(0,)*i)) for i in range(1,6)]
    counts[0] += base == floor
    neutral = sharp = marginal = False
    for masks in product(range(4),repeat=5):
        if not any(masks):
            continue
        v = row(order,masks)
        assert min(v)>=0 and sum(v)==243
        refused = sum((b&1)+(b>>1) for b in masks)
        extra = mass(v)-2685
        interim = sum((mass(row(order[:i],masks[:i]))-base[i-1])*9**(5-i)
                      for i in range(1,5))
        assert extra>=0 and interim>=0
        assert 45*extra+interim>=630*refused
        neutral |= extra==0
        sharp |= extra==14*refused and interim==0
        marginal |= extra==12*refused and interim==90*refused
    assert neutral and sharp
    counts[1] += marginal
    counts[2] += marginal and base == floor
    if order==(1,3,9,5,7):
        print(base,marginal)
assert counts == [60,60,60]
print("prefix optimal, marginal witness, both",counts)

# Independent forward check on each basis vector for a neutral refusal.
def forward(i):
    v = [int(i==j) for j in range(22)]
    for k in (1,3,9,5,7):
        u = v.copy()
        for j in range(22):
            h = (j+k)%22
            if j==0 and k==3:
                u[j] += v[j]
                u[h] += v[h]
            else:
                u[j] += v[h]
                u[h] += v[j]
        v = u
    return v


rows = list(zip(*(forward(i) for i in range(22))))
assert list(rows[0]) == row((1,3,9,5,7),(0,1,0,0,0))
assert mass(rows[0]) == 2685
low = [2]*12+[4]*2+[6]*8
high = [6]*8+[4]*2+[3]*2+[2]*10
def bound(v, stocks):
    return sum(a*b for a,b in zip(sorted(v),stocks))
assert list(rows[0]) == row((1,3,9,5,7),(0,)*5)
failed = [j for j,v in enumerate(rows) if bound(v,low)>=bound(v,high)]
assert failed == [1,2,5,7,11,14,18,20]
assert all((bound(rows[j],low),bound(rows[j],high))==(898,892) for j in failed)
print("readers with reversed witnesses",failed)
