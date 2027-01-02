"""Numerical controls for the reduced equations and exact payoff checks."""
from fractions import Fraction as F
from math import pi, sin, cos, sqrt, floor

a = 512*sqrt(2)
k = 1e-9


def j(x):
    return pi*(a*x*x/4+x)


def d(action):
    return 2*action/pi/(1+sqrt(1+a*action/pi))


def rate(x):
    return x/(pi*(a*x+2))


def trial(x, y, z, sign, dt):
    p, total = j(x), j(x)+j(y)
    r = d(total/2)
    initial = ((x-r)**2+(y-r)**2)/(2*(a*r+2))
    assert initial < k/5
    certified = sign == 1 and abs(z-0.5) <= 1/8
    if certified:
        assert initial+k*(1+cos(2*pi*z)) < k/2
    if sign == 0:
        return floor(z+100000000*(rate(x)-rate(y))) != floor(z)
    kick = dt*pi*k*sign
    for _ in range(8000000//dt):
        p += kick*sin(2*pi*z)
        x, y = d(p), d(total-p)
        assert 0.009 < x < 0.011 and 0.009 < y < 0.011
        z += dt*(rate(x)-rate(y))
        p += kick*sin(2*pi*z)
        if certified:
            assert 1/3 < z < 2/3
        if not 0 < z < 1:
            return True
    return False


for dt in (1000, 500):
    for sign in (-1, 0, 1):
        hits = 0
        for x, y in ((0.009981, 0.010019), (0.010015, 0.009993)):
            for i in range(32):
                hits += trial(x, y, (i+0.5)/32, sign, dt)
        print("step, sign, relative phase crossings out of 64", dt, sign, hits)
        if sign != 1:
            assert hits == 64
        else:
            assert hits <= 48

cases = 0
for ia in range(11):
    for ip in range(1, 5):
        for ix in range(11):
            for iy in range(11-ix):
                match, reward = F(ia, 10), F(ip, 4)
                x, y = F(ix, 10), F(iy, 10)
                cost = F(1, 10)
                def payoff(s):
                    return (match+(1-match)*s)*reward-cost
                assert (payoff(0) > 0) == (match*reward > cost)
                if match < 1:
                    assert (payoff(x) > payoff(y)) == (x > y)
                cases += 1
print(cases, "exact expected payoff cases")
