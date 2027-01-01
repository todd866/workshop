"""Fixed 27-kick jobs on identical producers with independent storage noise."""
from itertools import combinations, product
from math import prod, isclose, ceil

L = .75**2
LIMIT = 2*L/(5-3*L)
LEAF = LIMIT*(1-((15+3*L)/20)**27)


def vote(a, b, c):
    return .8*(4*a+b+c+3*b*c-4*a*b*c)/5


def partitions(items):
    if not items:
        yield ()
        return
    for i, j in combinations(items[1:], 2):
        group = (items[0], i, j)
        for rest in partitions(tuple(x for x in items if x not in group)):
            yield (group,)+rest


trees = list(partitions(tuple(range(9))))
assert len(set(trees)) == 280
for a, b, c in product((0., .1, .3, .6, 1.), repeat=3):
    correct = sum(prod((1+4*z)/5 if x == 0 else (1-z)/5
                       for z, x in zip((a, b, c), (i, j, k)))
                  for i, j, k in product(range(5), repeat=3)
                  if (j if j == k else i) == 0)
    assert isclose(vote(a, b, c), .8*(5*correct-1)/4, abs_tol=1e-12)


def best(m, retention):
    # Ages in ticks relative to the final output. Producers finish as late as possible.
    age = [27*(i//m) for i in range(9)]
    lower = {}
    for i, j, k in combinations(range(9), 3):
        inputs = [LEAF*retention**(age[t]-age[i]) for t in (i, j, k)]
        lower[i, j, k] = vote(*inputs)*retention**age[i]
    return max(vote(*sorted((lower[g] for g in tree), reverse=True)) for tree in trees)


ref = vote(*([vote(LEAF, LEAF, LEAF)]*3))
print('limit', LIMIT, 'parallel', ref)
for m in range(1, 10):
    assert isclose(best(m, 1), ref)
    low, high = 0., 1.
    for _ in range(42):
        mid = (low+high)/2
        if best(m, mid) > LIMIT:
            high = mid
        else:
            low = mid
    print(m, 27*ceil(9/m), *[round(best(m,r), 7) for r in (0, .99, .999, .9999, 1)], 'boundary', high)

# Three independent jobs and one immediate vote. Allow unequal job lengths.
def three(m, r):
    states = [LIMIT*(1-((15+3*L)/20)**n) for n in range(244)]
    # Enumerate in order from latest to earliest finish on one producer.
    # With two, the third job can end when the shorter final job begins.
    if m == 3:
        return vote(states[81], states[81], states[81])
    return max((vote(*sorted((states[i], states[j]*r**(i if m == 1 else 0),
                              states[243-i-j]*r**(i+j if m == 1 else min(i,j))), reverse=True)),
                i, j, 243-i-j) for i in range(1, 242) for j in range(1, 243-i))


for r in (.99, .999):
    print('single vote', r, three(1, r), three(2, r), three(3, r))
