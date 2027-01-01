"""Rational contraction certificate for repeated payer decisions."""
from fractions import Fraction as F
from itertools import product, combinations
from verify_transfer_payer import T, pairs, paths, intake, encounter, draw, transition
from verify_transfer_yield import capture

flip = F(1,4)


def row(pair, q):
    loose = [0]*3
    held = dict.fromkeys(pairs, 0)
    for path in paths:
        p = F(3**(3-sum(path)),64)
        dest = tuple(sorted(encounter(*pair,path)))
        if max(intake(*pair,path)) >= 6-q:
            held[dest] += p
        else:
            for t in dest:
                loose[t] += p/2
    return loose,held


def norm(d):
    return sum(map(abs,d))/2


def lip(q):
    rows = [row(k,q) for k in pairs]
    corners = [[a/sum(l) for a in l] for l,h in rows]
    assert min(sum(l) for l,h in rows) >= F(5,8)
    worst = 0
    for (v,r),(w,s) in combinations(rows,2):
        dl = [a-b for a,b in zip(v,w)]
        for x,y in product(corners,repeat=2):
            z = {ij:r[ij]-s[ij] for ij in pairs}
            for i,j in product(T,repeat=2):
                z[tuple(sorted((i,j)))] += dl[i]*y[j]+x[i]*dl[j]-sum(dl)*x[i]*y[j]
            assert sum(z.values()) == 0
            worst = max(worst,norm(z.values()))
    return worst


def update(x,q):
    out,(e,m,l) = transition(x,flip,q,1)
    return out,(5*e-2*l)/32


def distance(x,y):
    return norm(y[k]-x[k] for k in pairs)


if __name__ == "__main__":
    start = draw([F(1,3)]*3)
    for q,r in product((0,1),repeat=2):
        _,(e,m,l) = transition(start,flip,q,r)
        g = (5*e-2*l)/32
        assert F(9,100) < g < F(1,10) < g+F(1,16)
    centers = []
    for q in (0,1):
        coef = lip(q)
        assert coef == (F(268299,774400), F(4797,12800))[q] < F(3,8)
        x = start
        print("policy",q,"coefficient",coef)
        for i in range(7):
            y,g = update(x,q)
            d = distance(y,x)
            print(i,float(g),float(d))
            if i in (1,2,3):
                assert g + F(1,16) > F(955,10000)
                assert g > F(955,10000) if q else g < F(94,1000)
            if i == 3:
                centers.append(x)
                assert d <= F(61,100000)
                assert g >= F(9090,100000)
                assert g >= F(9648,100000) if q else g <= F(9250,100000)
            x = y
        # Enclose the fixed point by the residual at the seventh iterate.
        y,g = update(x,q)
        radius = distance(x,y)/(1-coef)
        err = F(7,20)*radius
        assert err < F(1,10**6)
        assert (F(96482,10**6) < g-err < g+err < F(96484,10**6) if q
                else F(92500,10**6) < g-err < g+err < F(92502,10**6))
        print("fixed gain",float(g-err),float(g+err))
        # One retained pair pays once. Gross capture is in [2,4].
        gross = sum(x[k]*capture(flip,*k) for k in pairs)
        paid = sum(x[k]*sum(row(k,q)[1].values()) for k in pairs)
        net = gross - F(19,200)*paid
        print("gross, paid, net, net error",*(float(a) for a in
              (gross,paid,net,(2+F(19,200))*radius)))
        tol = (2+F(19,200))*radius
        low = F(3620506 if q else 3614488,10**6)
        assert low < net-tol < net+tol < low+F(2,10**6)
        assert distance(x,centers[-1])+radius < F(1,500)
    assert distance(*centers) > F(2,500)
    print("centre distance",float(distance(*centers)))
