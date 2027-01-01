"""Reproduce the stationary contest, phase selection and clock checks."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import cos, pi
from check_ray_filter import SPECTRA, result

D = 4096
W = F(919359, 2621440)
U = lambda x: x-x*x/2
# Each class has a rotationally invariant stationary preparation. Rates
# here share a slowest speed for exact integration of cross contacts.
TYPES = (
    ((1, 1, 1), "rigid"),
    ((1, 1, 1), "thirds"),
    ((1, 1, 1), "free"),
    ((1, 3, 9), "free"),
    ((1, 1, 5), "pair"),
    ((1, 5, 9), "plus"),
    ((1, 5, 9), "minus"),
    ((1, 9, 5), "plus"),
    ((1, 3, 5), "plus"),
)


def char(t, m):
    # Real Fourier moments of the specified preparations.
    rate, kind = TYPES[t]
    i,j,k = m
    if i+j+k or sum(x*y for x,y in zip(rate,m)):
        return 0
    if kind == "free":
        return int(i == j == k == 0)
    if kind == "thirds":
        return int((j+2*k) % 3 == 0)
    if kind == "minus":
        return 1 if i % 2 == 0 else -1
    return 1


def pair(a,b):
    # Linear speed scale is irrelevant to the upper bound. Integer
    # relative windings here also give exact second moments.
    speeds = tuple((x+y)//2 for x,y in zip(TYPES[a][0],TYPES[b][0]))
    assert min(speeds) == 1
    def moment(m):
        return char(a,m)*char(b,m)
    def route(spec, base):
        row = [(m,c*D) for m,c in spec if c and not sum(x*y for x,y in zip(m,speeds))]
        mean = sum(c*moment(m) for m,c in row)
        second = sum(c*d*moment(tuple(i+j for i,j in zip(m,n)))
                     for m,c in row for n,d in row)
        return mean, second-2*mean*base+base*base, mean/D-second/(2*D*D)
    s,e,z = route(SPECTRA[0], 248)
    p,h,u = [sum(column)/3 for column in zip(*(route(spec,2496) for spec in SPECTRA[1:]))]
    return s,p,e,h,(z+4*u)/5


def classes():
    table = {(i,j):pair(i,j) for i,j in product(range(len(TYPES)),repeat=2)}
    tests = wins = 0
    for sample in combinations_with_replacement(range(len(TYPES)),4):
        s,p,e,h,z = [sum(col)/16 for col in zip(*(table[i,j] for i,j in product(sample,repeat=2)))]
        moment = lambda m: F(sum(char(i,m) for i in sample), 4)**2
        a = t = F(0)
        for i in range(3):
            u,v = [j for j in range(3) if j != i]
            t += moment([1 if j != i else -2 for j in range(3)])
            for k in (1,2):
                a += moment([0 if j == i else k if j == u else -k for j in range(3)]) / (k**4)
        r = F(sum(i in (0,1,2) for i in sample),4)
        m = F(max(sum(i in (5,6,8) for i in sample),sample.count(7)),4)
        assert s == 216+192*a+32*t and p == 2496-512*a/3
        assert h >= 131584*r*r
        gap = 15*D*D*(W-z)
        assert gap == 1060352*a+369408*(1-t)+3*e/2+6*h
        assert gap >= 1060352*a+50688*r*r+369408*(1-r)*(1-r-m)+3*e/2 >= 0
        if not gap:
            assert m == 1 and t == 1
            wins += 1
        tests += 1
    print("stationary mixtures",tests,"optima",wins)
    assert table[1,1][0] == 312 and table[1,1][-1] < W
    print("ternary stored", float(table[1,1][-1]))


def norm(q):
    return 5*q*q+6*q+3


def common():
    # Enumerate all compatible larger partners for each lower spacing.
    out = []
    for a in range(3,301):
        m = a+1
        while 5*(m-a)**2 < norm(a):
            b = F(2*m*norm(a)-a*norm(a)+(5*a+6)*(m-a)**2, norm(a)-5*(m-a)**2)
            if b.denominator == 1 and b > m:
                b = int(b)
                ratio = F(b-m,m-a)
                assert ratio**2 == F(norm(b),norm(a))
                assert (ratio*a+b)/(ratio+1) == m
                out.append((a,m,b))
            m += 1
    print("compatible triples",out)
    assert (142,282,15494) in out and not any(a==3 for a,m,b in out)
    for q in (142,282,15494):
        z = result((1,1+q,1+2*q), ((1,1,1),(0,1,2)))
        assert z[-1] == 0 and (z[0]+4*z[1])/5 == W


def selection(n, bias, steps):
    # Midpoint quadrature of the angular density. Rescale to unit mass.
    grid = [cos((j+0.5)*pi/n) for j in range(n)]
    h2 = [2*z*z-1 for z in grid]
    weights = [(1+bias*z)/n for z in grid]
    values = []
    for step in range(steps+1):
        m = sum(x*z for x,z in zip(weights,grid))
        h = sum(x*z for x,z in zip(weights,h2))
        assert abs(h) <= m+1e-12
        if step in (0,1000,2000,4000,8000,steps):
            values.append(m)
        if step == steps:
            break
        total = 29295584+124160*m*m-256*h*h
        weights = [x*(29295584+124160*m*z-256*h*y)/total
                   for x,z,y in zip(weights,grid,h2)]
        scale = sum(weights)
        weights = [x/scale for x in weights]
    return values


if __name__ == "__main__":
    assert __debug__, "Enable assertions"
    classes()
    common()
    x = selection(128,0.01,16000)
    y = selection(256,0.01,16000)
    assert max(abs(a-b) for a,b in zip(x,y)) < 1e-10
    assert all(a<b for a,b in zip(y,y[1:]))
    assert max(map(abs,selection(128,0,1000))) < 1e-10
    print("first moment",y)
