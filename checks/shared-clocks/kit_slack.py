"""Exact finite controls and polynomial integrals for KIT_SLACK.md."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from collections import Counter

if not __debug__:
    raise RuntimeError("Assertions required")

H = Q(1,5)


def law(t):
    p = ((Q(1,2)+t*t+t)/2, Q(1,2)-t*t, (Q(1,2)+t*t-t)/2)
    q = [Q(1,2)+H*(t+z) for z in (-1,0,1)]
    assert min(p)>0 and sum(p)==1 and 0 < min(q) and max(q)<1
    assert sum(a*b for a,b in zip(p,q)) == Q(1,2)
    assert sum(a*b*b for a,b in zip(p,q)) == Q(27,100)
    return list(zip(p,q))


def overlap(q,l):
    d = (l*q)%1
    return max(0,q-d)+max(0,q+d-1)


def miss(t,l):
    val = sum(p*overlap(q,l) for p,q in law(t))
    if l==1:
        assert val==H*(Q(1,2)+abs(t)/2-abs(t)**3)
    return val


def triangle(u):
    return 2*u**3/3-u**4


def integrate(f,degree):
    # Twice the integral on [0,1/2] by rational Lagrange interpolation.
    grid = [Q(j,2*degree) for j in range(degree+1)]
    def basis(j):
        b = [Q(1)]
        for k,x in enumerate(grid):
            if j==k:
                continue
            b = [(a-x*c)/(grid[j]-x) for a,c in zip([0]+b,b+[0])]
        return b
    coeff = [sum(f(x)*y for x,y in zip(grid,row))
             for row in zip(*(basis(j) for j in range(degree+1)))]
    for x in (Q(1,13),Q(1,17),Q(4,11)):
        assert sum(c*x**k for k,c in enumerate(coeff)) == f(x)
    return sum(c/((k+1)*2**k) for k,c in enumerate(coeff))


def limit(t):
    values = law(t)
    tie = sum(p*p for p,_ in values)
    return (sum(p*p*triangle(min(q,1-q)) for p,q in values)
            +(1-tie)*triangle(Q(1,2)-t)/625)


def exact():
    avg = integrate(lambda x:miss(x,1),3)
    diff = integrate(lambda x:miss(x,1)**2,6)-avg**2
    assert avg == H*Q(19,32) and diff == H*H*Q(191,107520)
    asym = integrate(limit,8)
    assert 0 < diff < asym < Q(1,50)
    print("two spokes, lag one",avg,diff,"long window",asym,float(asym))
    print("long window full, constrained, identical",
          Q(9271,10000),float(Q(9271,10000)-asym),Q(73,100))


def finite():
    count = configurations = 0
    for m in (3,5,7):
        ts = [Q(i,m) if 2*i<m else Q(i-m,m) for i in range(m)]
        for t in ts:
            for _,q in law(t):
                d = q.denominator
                for l in range(1,12):
                    # Actual right-lead record on a full rational orbit.
                    record = [(Q(i,d)-l*q)%1<q and Q(i,d)<q for i in range(d)]
                    assert Q(sum(record),d)==overlap(q,l)
                    count += 1
        for k in (1,2,3):
            if m>5 and k>2:
                continue
            groups = list(product(range(m),repeat=2*k-1))
            linked = [v+((sum(v[:k])-sum(v[k:]))%m,) for v in groups]
            for j in range(2*k):
                assert len({v[:j]+v[j+1:] for v in linked}) == len(groups)
            for l in range(1,14):
                z = [miss(t,l) for t in ts]
                full = (sum(z)/m)**(2*k)
                joint = sum(prod(z[i] for i in v) for v in linked)/len(groups)
                bins = [Q(0)]*m
                for v in product(range(m),repeat=k):
                    bins[sum(v)%m] += prod(z[i] for i in v)/m**(k-1)
                assert joint == sum(v*v for v in bins)/m
                assert joint >= full and (l!=1 or joint>full)
                configurations += len(linked)
    print("rational duty comparisons",count,"joint terms",configurations)


def social():
    cases = 0
    for d,a,c,g in product((2,4,6,8),(Q(0),Q(1,2),Q(1)),(Q(1,8),Q(2,3)),(Q(1,2),Q(1))):
        for j in range(2*d+1):
            p = Q(j,2*d)
            gap = 0
            for others in product((0,1),repeat=d-1):
                r = sum(others)
                weight = p**r*(1-p)**(d-1-r)
                payer = g/d - (1-a)*c - a*(r+1)*c/d
                other = (g/d if r else 0) - a*r*c/d
                gap += weight*(payer-other)
                cases += 1
            assert gap*d == g*(1-p)**(d-1)-c*(d-(d-1)*a)
    print("individual comparisons",cases)


if __name__ == "__main__":
    exact()
    finite()
    social()
