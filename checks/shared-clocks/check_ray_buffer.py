"""Exact bounds, finite port controls and numerical composition for CLOCK_RAY_BUFFER.md."""
from fractions import Fraction as Q
from math import cos, pi, sin

N = 2048
F = 9/64
L = 39/128
K = 1/200


def constants():
    m = Q(9,10)
    assert Q(9,256)*Q(2,9)*m*m-cost_bound()-Q(1,N) > Q(1,1300)
    assert Q(7,10)*Q(17,256)-Q(3,10)*Q(17,128)-cost_bound()-Q(1,N) > Q(1,1300)
    assert (1-Q(1,65536))*(1+Q(3,51200)) > 1+Q(1,25000)
    assert Q(17,256)*Q(15,N) < Q(1,N)
    assert Q(17,256)*Q(139,2*N)**2 < Q(1,N)
    assert Q(199,200)**76 > Q(1,2)


def cost_bound():
    return Q(38,10000)+Q(1,1000)+Q(1,5000)


def window(r):
    r %= 1
    return sin(pi*N*r)/(N*sin(pi*r)) if r else 1.


def uptake(r):
    return L-window(r)**2/16-window(2*r)**2/256


def direct(r):
    values = []
    for i in range(11):
        delivered = sum(((1+cos(2*pi*(i/11+j*r)))/2)**2 for j in range(N))/N
        values.append(delivered-delivered**2/2)
    return sum(values)/len(values)


def controls():
    for r in (1.,2.,1/2,1.00001,1.02,1.6,2**.5,pi,1/7,5/2):
        assert abs(direct(r)-uptake(r)) < 1e-11
    assert uptake(1.) == L-17/256
    # One common fundamental. Each parity class gets ten complementary pairs.
    odd = [k for i in range(100,110) for k in (i,239-i)]
    even = [k for i in range(110,120) for k in (i,239-i)]
    w = odd+even
    assert sorted(w) == list(range(100,140)) and sum(odd) == sum(even)
    pairs = [(i,j) for i in w for j in w if i != j]
    assert all((k*j)%i for i,j in pairs for k in (1,2))
    worst = min(uptake(j/i) for i,j in pairs)
    assert worst > L-1/N
    print("10 direct port averages and",len(pairs),"commensurate pairs. Worst",worst)


def run(order, locked=.495, lam=.275, steps=800, err=.1, linear=False):
    # A gets the local upper endpoint, C its lower endpoint. The angular
    # moments use exact harmonic coefficients with a numerical truncation.
    p = [1-.01-locked, locked, .01]
    moments = [1.]+[0.]*order
    h = 2*pi/512
    rho = [1.]+[(1+sin(i*h)/(i*h))/2 for i in range(1,order+1)]
    a,b = (4/9)*cos(err)**76,(1/36)*cos(2*err)**76
    d,e = (4/9)*cos(err)**38,(1/36)*cos(2*err)**38
    la,lb,lc = (3/8,)*3 if linear else (L,L-17/256,L-1/N)
    first = None
    for i in range(steps):
        _,pb,pc = p
        m,t = moments[1:3]
        cw = (1-lam)*lc+lam*F-K
        x = lam*F*((1+pc)*a*m+pb*d)/2
        y = lam*F*((1+pc)*b*t+pb*e)/2
        av = (1-lam)*la+lam*F
        bv = (1-lam)*lb+lam*(F+(1+pb)/2*(35/128-F)+pc*F*(d*m+e*t))
        cv = cw+2*x*m+2*y*t
        denom = sum(v*p0 for v,p0 in zip((av,bv,cv),p))
        p = [v*p0/denom for v,p0 in zip((av,bv,cv),p)]
        moments.extend((0.,0.))
        u = moments
        moments = [1.]+[rho[j]*(cw*u[j]+x*(u[j-1]+u[j+1])+
                    y*(u[abs(j-2)]+u[j+2]))/cv for j in range(1,order+1)]
        if not i:
            first = moments[1]
    return first,moments[1],p[2]


def populations():
    for l in (.25,.275,.30):
        for b,linear in ((.495,False),(0.,False),(.495,True)):
            x = run(96,b,l,linear=linear)
            y = run(160,b,l,linear=linear)
            print("share of joint route, initial B, linear, first m, last m, last C",
                  l,b,linear,*y)
            assert max(abs(u-v) for u,v in zip(x,y)) < 1e-8
            if linear:
                assert y[2] < .01
            elif b:
                assert y[0] > 0 and y[1] > .9 and y[2] > .99
            else:
                assert y[0] == y[1] == 0 and y[2] < .01


if __name__ == "__main__":
    assert __debug__, "Enable assertions"
    constants()
    controls()
    populations()
