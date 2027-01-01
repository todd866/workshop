"""Check every deterministic policy directly from connection success rates."""
from fractions import Fraction as Q
from itertools import product


def output(paths, open_new):
    return (1-Q(1, 4)**(paths+open_new)) * (1-Q(open_new, 8))


def limit(s):
    free = max(s*output(1,a)+(1-s)*output(2,a) for a in range(2))
    paid = max(s/2*(Q(19,20)*output(1,a)+output(1,b)) +
               (1-s)*output(2,b) for a,b in product(range(2), repeat=2))
    return 1-free/paid


samples = {Q(i,1000) for i in range(1001)} | {Q(320,699), Q(3008,5701)}
for s in samples:
    r = limit(s)
    assert r <= Q(65,7233)
    assert (r == Q(65,7233)) == (s == Q(13,25))
    assert (32*r > Q(1,4)) == (Q(320,699) < s < Q(3008,5701))
    assert 27*r < Q(1,4)
assert 28*limit(Q(13,25)) > Q(1,4)
for weights in [(4,3,3), (7,2,1), (6,2,2), (13,4,3), (14,3,3)]:
    s = Q(sum(w*w for w in weights),sum(weights)**2)
    print(weights, s, 32*limit(s)>Q(1,4))
print(len(samples), "exact policy comparisons passed")
