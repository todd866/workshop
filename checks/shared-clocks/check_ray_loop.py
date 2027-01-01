"""Small deterministic checks for CLOCK_RAY_LOOP.md. No large trajectories needed."""
from fractions import Fraction as F
from itertools import product
from math import cos, pi, prod, sin, sqrt
from random import Random

N = 2**22


def multiplicity(n):
    return F(7,8) if n == 1 else F(1,2**(n+2))


def harmonics(repeats):
    """Integer coefficients of 16^r H(x)^r by convolution."""
    row = {0:1}
    for _ in range(repeats):
        row = {k:sum(row.get(k-j,0)*c for j,c in zip(range(-2,3),(1,4,6,4,1)))
               for k in range(min(row)-2,max(row)+3)}
    assert sum(row.values()) == 16**repeats
    return row


def witness():
    rates = range(100,140)
    assert sum(1 for a,b,c in product(rates,repeat=3) if a!=b and b+c == 2*a)==760
    numerator = 0
    total = 0
    eq = 0
    one,two = harmonics(1),harmonics(2)
    for a in rates:
        choices = [b for b in rates if b!=a]
        for b in choices:
            assert all(k*b%a for k in one if k)
            for c in choices:
                total += 1
                if b==c:
                    numerator += sum(v*v for k,v in two.items() if k and k*b%a==0)
                else:
                    if b+c==2*a:
                        eq += 1
                    numerator += sum((v*w)**2 for j,v in one.items() for k,w in one.items()
                                     if (j or k) and (j*b+k*c)%a==0)
    assert eq == 760 and total == 40*39**2
    full = multiplicity(2)*F(numerator,2*total*16**4)
    lower = F(eq,16*total*256)
    assert full >= lower
    assert lower - F(7,8*N) > F(1,10**6)
    print("ordered two-gate routes",total,"AP witnesses",eq)
    print("persistent two-gate loss",full,float(full))
    print("lower edge using only AP routes",float(lower-F(7,8*N)))
    assert F(7,8*N) + F(1,2**40) < F(1,2048)
    for l in (F(1,4),F(27,100)):
        assert l*F(9,64)*F(9,50)-F(1,200)-F(1,2048)>F(1,1300)
        assert (1-l)*F(7,8)*F(17,256)-l*F(17,128)-F(1,200)-F(1,2048)>F(1,1300)


def window(x,n):
    return 1. if x%1 == 0 else sin(pi*n*(x%1))/(n*sin(pi*(x%1)))


def spectrum(rs,reps,n):
    tables = [harmonics(k) for k in reps]
    scale = 16**sum(reps)
    mean = prod(row[0] for row in tables)/scale
    second = 0.
    for ks in product(*tables):
        coeff = prod(row[k] for k,row in zip(ks,tables))/scale
        second += (coeff*window(sum(k*r for k,r in zip(ks,rs)),n))**2
    return mean-second/2


def direct(rs,reps,n):
    grids = [range(4*k+1) for k in reps]
    total = 0.
    for pos in product(*grids):
        us = [x/len(g) for x,g in zip(pos,grids)]
        x = sum(prod(((1+cos(2*pi*(u+s*r)))/2)**(2*p) for u,r,p in zip(us,rs,reps))
                for s in range(n))/n
        total += x-x*x/2
    return total/prod(map(len,grids))


def finite():
    count = 0
    for rs in ((100/117,134/117),(1.,1.),(sqrt(2),sqrt(3)),(1.25,1.5)):
        for reps in ((1,1),(1,2),(2,2)):
            for n in (1,7,73):
                assert abs(spectrum(rs,reps,n)-direct(rs,reps,n))<1e-12
                count += 1
    print("independent angular checks",count)


def project(v):
    s = sum(v[::2])-sum(v[1::2])
    return [x-(-1)**i*s/40 for i,x in enumerate(v)]


def rounding():
    rng = Random(113)
    count = 0
    for _ in range(24):
        raw = [1+rng.random() for _ in range(40)]
        x = project(raw)
        for b in (3,127,10**6):
            k = project([F(int(u*b),b) for u in raw])
            assert sum(k[::2])==sum(k[1::2])
            assert all((v*40*b).denominator==1 for v in k)
            for i,j in product(range(40),repeat=2):
                if i!=j:
                    assert abs(x[j]/x[i]-float(k[j]/k[i]))<=24/b
                    count += 1
    print("periodic ratio checks",count)


if __name__=="__main__":
    assert __debug__, "Enable assertions"
    witness()
    finite()
    rounding()
