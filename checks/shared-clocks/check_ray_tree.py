"""Arithmetic, direct angular and population controls for CLOCK_RAY_TREE.md."""
from fractions import Fraction as F
from itertools import product
from math import comb, cos, isclose, pi, sin

BASE, COST = F(9,64), F(38,10000)


def bounds():
    assert F(199,200)**76 > F(1,2)
    assert 32**2*F(2,3)**40 < F(1,12)
    assert BASE/32 > COST
    assert BASE*(1+F(1,18))-COST > BASE*F(41,40)
    assert BASE*(1+F(17,18*40))-COST < BASE*F(999,1000)
    assert F(255,256)*(1+F(1,144)) > 1+F(1,400)
    assert BASE*(1+F(17,18)) == F(35,128)
    assert comb(40,20)//2 == 68923264410


def wiring():
    # A Fourier index on each terminal must pull back to a multiple of g.
    checks = 0
    for n in (4,6,8,10,12):
        good = []
        for rest in product((0,1), repeat=n-1):
            leaves = (0,)+rest
            if sum(leaves) != n//2:
                continue
            checks += 1
            modes = []
            for i,j in product(range(-2,3), repeat=2):
                if i == j == 0:
                    continue
                if all((i,j)[side] == i*(-1)**k for k,side in enumerate(leaves)):
                    modes.append((i,j))
            if modes:
                good.append(leaves)
                assert modes == [(r,-r) for r in (-2,-1,1,2)]
        assert good == [(0,1)*(n//2)]
    print("balanced wiring checks",checks)


def impacts():
    for k in range(1,513):
        v = [F((k*(i+17)**2+i*i)%131+1,131) for i in range(40)]
        u = sum(v[::2])-sum(v[1::2])
        w = [x-(-1)**i*u/40 for i,x in enumerate(v)]
        assert sum(w[::2]) == sum(w[1::2]) == sum(v)/2 > 0
        assert sum(x*x for x in v) == sum(x*x for x in w)+u*u/40
        assert [x+(-1)**i*u/40 for i,x in enumerate(w)] == v
    print("projected rate and energy checks",512)


def angular():
    def h(t):
        return ((1+cos(t))/2)**2
    # Two terminal phases with relative separation d. Sum the binomial
    # noise distribution, independently of the Fourier formula.
    grid = [2*pi*i/17 for i in range(17)]
    assert abs(sum(h(t)**2 for t in grid)/17-35/128) < 1e-14
    for err in (0.,.04,.1):
        for d in (0.,.4,1.,2.2,pi):
            direct = sum(comb(76,j)/2**76*h(t)*h(t-d+(2*j-76)*err)
                         for t in grid for j in range(77))/17
            assert isclose(direct,float(BASE)*(1+2*a1(err)*cos(d)+2*a2(err)*cos(2*d)),
                           rel_tol=1e-12,abs_tol=1e-13)
    print("angular and noise checks",15)


def a1(e):
    return 4/9*cos(e)**76


def a2(e):
    return 1/36*cos(2*e)**76


def run(assort, m, order, steps=400):
    # Truncated cosine moments. Retain log odds to avoid round-off at fixation.
    from math import exp, log
    u = [1.,m]+[0.]*(order-1)
    eta = float(COST/BASE)
    odds = log(1/99)
    a,b = a1(.1),a2(.1)
    decay = [1.]+[(1+sin(j*pi/16)/(j*pi/16))/2 for j in range(1,order+1)]
    for _ in range(steps):
        p = 1/(1+exp(-odds))
        q = assort+(1-assort)*p
        v,w = q*a*u[1],q*b*u[2]
        f = 1-eta+2*v*u[1]+2*w*u[2]
        odds += log(f)
        u.extend((0.,0.))
        u = [1.]+[decay[j]*((1-eta)*u[j]+v*(u[j-1]+u[j+1])+
                   w*(u[abs(j-2)]+u[j+2]))/f for j in range(1,order+1)]
    return odds,u[1]


def populations():
    for r,m in ((.5,.01),(0.,.01),(.5,0.)):
        a,b = run(r,m,64),run(r,m,128)
        assert max(abs(x-y) for x,y in zip(a,b)) < 1e-8
        if r and m:
            assert b[0] > 15 and b[1] > .5
        else:
            assert b[0] < -14
        print("assortment, initial moment, final log odds and moment",r,m,b)


if __name__ == "__main__":
    assert __debug__, "Enable assertions"
    bounds()
    wiring()
    impacts()
    angular()
    populations()
