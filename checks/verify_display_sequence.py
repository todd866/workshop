"""Audit fixed presentation orders and all jointly optimal two-bit records."""
from itertools import combinations, permutations
from collections import Counter
from verify_partial_display import leaves, groups, hits, best

g = groups[2]
optimal = {frozenset(b[0] for b in parts if len(b)==1) for parts in leaves(g)
           if all(sum(hits(b,k) for b in parts)==best(g,k,2) for k in (2,3))}
assert optimal == {frozenset(w for w in g if w[i]==s)
                   for i in range(4) for s in range(2)}

# Fix the parity labels and order each sample by a single global ranking of contexts.
# A ranking is fully specified for this calculation by its ordered parity classes
# and the set of dependent samples. Enumerate all rankings directly.
hist = Counter()
for order in permutations(range(8)):
    balanced = [tuple(x.bit_count()%2 for x in sample)
                for sample in combinations(order,4)
                if sample[0]^sample[1]^sample[2]^sample[3]
                and sum(x.bit_count()%2 for x in sample)==2]
    assert len(balanced)==24
    for i in range(4):
        total = 32 + sum(w[i] for w in balanced)
        hist[total]+=1
        hist[88-total]+=1
print(sorted(hist.items()))
print(sum(n for x,n in hist.items() if 37*(56+2*x)>5250),sum(hist.values()))
assert min(hist)==32 and max(hist)==56
assert sum(hist.values())==40320*len(optimal)
assert sum(n for x,n in hist.items() if 37*(56+2*x)>5250)==192768
for u in range(297):
    v = 296-u
    scores = [37*(56*296+2*(x*u+(88-x)*v)) for x in hist]
    assert (min(scores)>5250*296) == (135<u<161)
    if u==v:
        assert len(set(scores))==1
