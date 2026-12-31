"""Exhaust phase offsets, single-cue policies and the access boundaries."""
from fractions import Fraction as F
from itertools import product
from verify_resonant_input import pulse, run, signs


def mark(a, b, d, delay):
    wave = pulse(a, b, d, 0)
    x, y, z = run((0, 0, 0), wave[delay:] + wave[:delay])
    return -x*y*z


cases = []
for a, b, d, u, v in product(signs, repeat=5):
    for i, j in product(range(4), repeat=2):
        busy = u*v
        route = -mark(a, b, d, i)*mark(a*u, b, d*v, j)
        assert route == -256*busy
        cases.append((u, v, busy))
assert len(cases) == 512
for cue in (0, 1):
    for policy in product(signs, repeat=2):
        matches = sum(policy[row[cue] > 0] == row[2] for row in cases)
        assert 2*matches == len(cases)

# Evaluate the original split directly for each of three equiprobable
# encounter labels. Two cause a split when the windows coincide.
def net(gross, cost, t, same):
    return sum((gross/(2 if same and label != 0 else 1) if same else gross*t)
               - cost for label in range(3))/3


x = F(153, 14276)
wrong = (1-x)/22 + 21*x/22
income = 6-12*wrong
bill = 5+7*(wrong-x)
for t in [F(k, 1000) for k in range(1001)] + [F(2, 3), F(1011, 1016)]:
    fixed = sum(net(F(6), 4, t, same) for same in (True, False))/2
    other = net(income, bill, t, False)
    occupied = net(income, bill, t, True)
    assert other < fixed
    assert (fixed > 0) == (3*t > 2)
    assert (other > 0) == (1016*t > 1011)
    if fixed <= 0:
        assert max(other, occupied) < 0
print('512 phases, 8 single-cue policies, 1003 access levels passed')
