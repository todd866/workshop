"""Exact controls for common amplitudes and minimum-capacity tripods."""
from fractions import Fraction as F
from itertools import product

bits = range(2)
amplitudes = {(2*b+c, b, c): F(1, 2) for b,c in product(bits, repeat=2)}
for axis, size in enumerate((4,2,2)):
    gram = [[0 for _ in range(size)] for _ in range(size)]
    for x,a in amplitudes.items():
        for y,b in amplitudes.items():
            if x[:axis]+x[axis+1:] == y[:axis]+y[axis+1:]:
                gram[x[axis]][y[axis]] += a*b
    assert gram == [[F(i==j,size) for j in range(size)] for i in range(size)]

def cuts(arms):
    return tuple(min(sum(w for i,w in enumerate(arms) if (i==j)==hub)
                     for hub in (False, True)) for j in range(3))

def price(arms):
    w = sum(arms)
    return 2*w/(w-1/sum(1/F(a) for a in arms))

removed = 0
for t in product(range(1,25), repeat=3):
    u = cuts(t)
    assert cuts(u) == u
    if t != u:
        assert sum(u) < sum(t) and price(u) > price(t)
        removed += 1
assert cuts((2,1,1)) == cuts((3,1,1)) == (2,1,1)
print("3 reductions, 13824 tripods,",removed,"strict savings")
