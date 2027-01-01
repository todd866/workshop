"""Finite expected payoffs, no stationary approximation or Monte Carlo."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import comb


def terms(j):
    a, b = 1-Q(7,10)**j, 1-Q(4,5)**j
    d, f = (9*(1+a)+4*(1+b))/50, Q(6,25)*(a+b)
    return d+f, 15*d-Q(1221,20)*f


def pairs(state):
    return sum(i == j for i,j in combinations(state,2))


# Enumerate every move in a small population to verify the pair-count drift.
for state in product(range(3), repeat=4):
    actual = predicted = 0
    for i, slot in enumerate(state):
        j = state.count(slot)-1
        h, _ = terms(j)
        predicted += h*(1-j)/4
        for dest in range(3):
            after = state[:i]+(dest,)+state[i+1:]
            actual += h*(pairs(after)-pairs(state))/12
    assert actual == predicted

c = Q(115,256)
slope = Q(9,20)-Q(19,100)*c
base = Q(10752,25)
loss = Q(1569,250)
initial = 0
for j in range(116):
    alarm, gain = terms(j)
    assert (c-j)*alarm <= c*Q(13,50)-slope*j
    assert gain >= Q(39,10)-loss*j
    initial += Q(comb(115,j)*255**(115-j),256**115)*gain
assert 347*initial < base
print("random redraw margin", float((347*initial-base)/348))

m = c
total = 0
for t in range(256):
    margin = (347*(Q(39,10)-loss*m)-base)/348
    assert margin > (-Q(4,25) if t < 64 else Q(3,50))
    if t in (0,64,255):
        print(t, "expected margin lower bound", float(margin))
    total += margin
    m += (c*Q(13,50)-slope*m)/58
assert total > 256*Q(1,200)
print("256 round mean lower bound before timing costs",float(total/256))
print("81 states, 116 occupancy cases, 256 rounds passed")
