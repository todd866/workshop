"""Transfer a jointly optimal two-bit ecological record to a random ordered display."""
from itertools import permutations, product
from collections import Counter
from fractions import Fraction as F
from verify_joint_questions import groups, refinements, hits, best

def leaves(group):
    for split in refinements(group):
        for children in product(*(refinements(s) for s in split)):
            yield tuple(block for side in children for block in side)

singletons = []
for g in groups:
    choices = {sum(len(b)==1 for b in partition) for partition in leaves(g)
               if all(sum(hits(b,k) for b in partition)==best(g,k,2) for k in (2,3))}
    singletons.append(choices)
print(singletons)
assert singletons == [{1},{4},{3},{4},{1}]

# Four distinct contexts in F2^3 are dependent exactly when their XOR is zero.
counts = Counter(tuple(i.bit_count()%2 for i in (a,b,c,d))
                 for a,b,c,d in permutations(range(8),4) if a^b^c^d)
assert sum(counts.values())==56*24
assert all({counts[w] for w in g}=={n} for g,n in zip(groups,[0,96,96,96,0]))
partial=sum(counts[g[0]]*next(iter(s)) for g,s in zip(groups,singletons))
assert partial==44*24
q=(F(1,5)*70/F(37,125)-44)/12
assert q==F(61,222)<F(1,3)
print('Partial successes',partial,'out of',70*24,'threshold',q)
