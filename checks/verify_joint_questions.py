"""For a record frozen before queries arrive, price a bundle of distinct questions."""
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb
from fractions import Fraction as F
from verify_association_steps import groups,refinements

@lru_cache(None)
def hits(g,k):
    return sum(max(Counter(tuple(w[i] for i in query) for w in g).values())
               for query in combinations(range(4),k))

@lru_cache(None)
def best(g,k,depth):
    if depth==0:
        return hits(g,k)
    return max(sum(best(child,k,depth-1) for child in children) for children in refinements(g))

expected = [(44,52,61,64), (32,40,58,64), (20,32,56,64), (20,32,56,64)]
for k,row in enumerate(expected,1):
    scores=[F(sum(best(g,k,d) for g in groups),16*comb(4,k)) for d in range(4)]
    assert scores == [F(x,64) for x in row]
    print(k,scores)

# Compare the omission shortcut to the actual parity answers on every possible leaf.
for group in groups:
    for size in range(1,len(group)+1):
        for g in combinations(group,size):
            for k in range(1,5):
                direct=sum(max(Counter(tuple(sum(w[:i]+w[i+1:])%2 for i in q)
                                       for w in g).values())
                           for q in combinations(range(4),k))
                assert direct == hits(g,k)

@lru_cache(None)
def both(g,d):
    if not d:
        return F(hits(g,2),6)+F(hits(g,3),4)
    return max(sum(both(h,d-1) for h in halves) for halves in refinements(g))

# Equality with the sum of separate maxima proves a common encoder exists.
assert sum(both(g,2) for g in groups)/16 == F(29,32)+F(7,8)
for t in [F(i,50) for i in range(51)]+[F(227,1503)]:
    a = (29-t)/32
    balance = 11-1/(1-a)
    for p in [F(i,20) for i in range(1,20)]+[F(125,148),F(1,3)]:
        mean = p+(1-p)*a
        full = 1/mean-F(3,10)
        partial = a/mean-F(2,10)
        after = p*full/(p*full+(1-p)*partial)
        weight = p*(1-p)*(1-a)/(mean*(8-p))
        assert 0 < weight < 1
        assert after == p+weight*(balance-p)
        assert (after > p) == ((3+t)*(11-p)>32)
print("Shared optimum and frequency updates checked")
