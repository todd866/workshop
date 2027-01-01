"""Exact resource comparison and a control with rejected excess requests."""
from fractions import Fraction as Q
from verify_echo_rewire import lump, evolve
from verify_echo_residual import round_cost
from verify_echo_loop import value


def scores(n):
    out = []
    for extra in range(4):
        groups = [2]*(3-extra)+[1]*(2*extra)
        a, b = [round_cost(n, groups, t) for t in (0, 1)]
        out.append(value(*[{k: Q(v,r[2]) for k,v in r[1].items()} for r in (a,b)], n, 3))
    return out


def audit(n, rows, laws):
    x,y,z,w = scores(n)
    target = (x+3*z)/4
    print(n, 'response by extras', *map(float, (x,y,z,w)))
    print('curvature', float(x+z-2*y), 'triangle', float(target))
    if n == 1:
        assert x < y < z and x+z < 2*y
        assert (y+z)/2 > target
    if not (x < y < z < w and x+z > 2*y):
        assert n != 44
        return
    # Independent Bernoulli access under a hard cap forces one request rate to zero.
    assert (x+2*y+z)/4 < target
    assert (x+z)/2 < target < z
    # Excess requests randomly lose one extra. No load penalty beyond clipping.
    pay = [x,y,z,z]
    rewards = {name: sum(pay[3-j]*v for j,v in dist.items())/16 for name,dist in laws.items()}
    assert rewards['odd'] == target
    assert all(target > v for name,v in rewards.items() if name != 'odd')
    print('best alternative', max((float(v), k) for k,v in rewards.items() if k != 'odd'))
    if n == 44:
        for j in range(201):
            r = Q(j, 300)
            weights = [1-3*r/2]+[r/2]*3
            assert sum(weights) == 1 and min(weights) >= 0
            assert weights[1]+weights[2] == r
            assert (weights[1] == r*r) == (j in (0,150))
            assert weights[0]*x+sum(weights[1:])*z == x+3*r*(z-x)/2
        top = rewards["odd"]
        second = max(v for k,v in rewards.items() if k != "odd")
        assert top-second > 2*Q(1, 10000)*top
        print("low-rate bound",float(1-Q(1,10000)*top/(top-second)))
        for rate in (0.0001, 0.001, 0.01):
            evolve(rows, rewards, rate)


if __name__ == '__main__':
    rows, laws = lump(True)
    for n in (1,4,12,28,44):
        audit(n, rows, laws)
