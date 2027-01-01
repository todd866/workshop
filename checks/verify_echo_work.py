"""Optimise a finite menu of thermal preparations at fixed expected work."""
from math import log, exp, isclose, sqrt
from itertools import product


def price(p, sudden):
    gap = log(p/(1-p))
    assert isclose(1/(1+exp(-gap)), p)
    slow = 2*(log(2*p)-(1-p)*gap)
    fast = (2*p-1)*gap
    assert fast >= slow-1e-12
    assert isclose(fast-slow, -log(4*p*(1-p)), abs_tol=1e-12)
    return fast if sudden else slow


def drive(b, l):
    return (2*l+(15+3*l)*b)/20


def solve(cap, sudden):
    # One unit of budget is 0.01 kBT per pair of inputs. Round costs up.
    from math import ceil
    menu = [(ceil(100*price(i/1000, sudden)), (2*i/1000-1)**2, i)
            for i in range(501, cap+1)]
    best = [0.]
    paths = [()]
    for w in range(1, 3001):
        v, spent, p = max((drive(best[w-c], l), c, i) for c, l, i in menu if c <= w)
        assert v >= best[-1]-1e-12
        best.append(v)
        path = paths[w-spent]+(p,)
        assert path == tuple(sorted(path))
        paths.append(path)
    first = next(w for w, b in enumerate(best) if b > (3-sqrt(5))/8)
    print('cap, sudden, first cents, schedule per mille', cap, sudden, first, paths[first])
    for w in (100, 300, 1000, 3000):
        choices = []
        for depth in range(8):
            n = 3**depth
            v = best[w//n]
            for _ in range(depth):
                v = .8*v*(6+3*v-4*v*v)/5
            choices.append((v, n))
        print(w, 'serial', round(best[w], 7), 'best', max(choices))
    # Every sequence of up to three items from a small sub-menu respects the bound.
    for seq in product(menu[::80], repeat=3):
        cost, b = 0, 0.
        for c, l, _ in seq:
            b = drive(b, l)
            cost += c
        assert b <= best[cost]+1e-12


for cap in (875, 999):
    for sudden in (False, True):
        solve(cap, sudden)

# A feasible parallel schedule that beats every serial schedule under the cap.
cap = .875
l = (2*cap-1)**2
serial_limit = 2*l/(5-3*l)
v = 0.
for _ in range(27):
    v = drive(v, l)
for _ in range(2):
    v = .8*v*(6+3*v-4*v*v)/5
assert v > serial_limit
print('serial limit and nine-pair bias', serial_limit, v)
print('expected preparation costs', *(243*price(cap, flag) for flag in (False, True)))
