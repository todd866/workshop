"""Exhaustive three-register checks and finite reference budgets."""
from itertools import product
from fractions import Fraction as Q
from math import log, prod
from verify_echo_triples import B, F, J, counts

words = list(product(range(5), repeat=3))
seen = set()
for a, b, c in words:
    z, u, v = b if b == c else a, (b-a)%5, (c-a)%5
    seen.add((z, u, v))
    x = (z-u if u == v else z)%5
    assert (x, (x+u)%5, (x+v)%5) == (a, b, c)
assert len(seen) == 125


def step(b, r):
    return r*b*(6+3*b-4*b*b)/5


for i in range(11):
    b = Q(i, 10)
    p, q = (1+4*b)/5, (1-b)/5
    def likelihood(word, ref):
        return prod(p if x == ref else q for x in word)
    correct = 0
    for word in words:
        a, x, y = word
        vote = x if x == y else a
        assert likelihood(word, vote) == max(likelihood(word, j) for j in range(5))
        if vote == 0:
            correct += likelihood(word, 0)
    assert 5*correct == 1+4*step(b, 1)
assert step(Q(3, 8), Q(16, 21)) == Q(3, 8)
for start in (.09, .1, .4):
    b = start
    for _ in range(500):
        b = step(b, .8)
    print('retention 0.8', start, b)


def info(b):
    return sum(t*log(5*t) for t in [(1+4*b)/5]+[(1-b)/5]*4 if t)


def accuracy(b):
    p, q = (1+4*b)/5, (1-b)/5
    repair = counts(F, 500*q*F**3)
    idle = counts(J, 500*p*J**3)
    return sum(max(x,y) for x,y in zip(repair, idle))/(200*B**3)


b = Q(1, 5)
for n in range(6):
    assert info(float(b)) <= 3**n*info(.2)+1e-12
    print(3**n, float(b), float(accuracy(b)), info(float(b)), 3**n*info(.2))
    b = step(b, 1)
print('flat', float(accuracy(Q(0))))

# Compare allocation of a fixed supply among groups of repeated uses.
def conditional(z, mask):
    a = counts(F, 500*int(z == 4)*F**3)
    b = counts(J, 500*int(z == 0)*J**3)
    return Q(sum(a[i] if mask >> i & 1 else b[i] for i in range(4)), 200*B**3)


rates = [[conditional(z, mask) for z in range(5)] for mask in range(16)]
b = Q(1, 5)
for depth in range(6):
    weights = [(1+4*b)/5]+[(1-b)/5]*4
    def expectation(values):
        return sum(w*x for w, x in zip(weights, values))
    best = max(rates, key=expectation)
    mu = expectation(best)
    assert mu == accuracy(b)
    shared = expectation([(x-mu)**2 for x in best])
    groups = 243//3**depth
    var = shared/groups + expectation([x*(1-x) for x in best])/243
    assert var >= mu*(1-mu)/243
    print('sources per group', 3**depth, 'groups', groups, 'sd', float(var)**.5,
          'chance below flat in long run per reference',
          float(sum(w for w,x in zip(weights,best) if x < accuracy(Q(0)))))
    b = step(b, 1)
