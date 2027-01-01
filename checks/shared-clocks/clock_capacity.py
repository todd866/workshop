"""Count near-resonances and test the bandwidth trade using the full mass formula."""
from math import sqrt, pi, floor
from cmath import exp

R,E,F = 2.,.4,.4
def root(e):
    return sqrt(1-(2*e-e*e)/R)
z = root(E)-F/R
k = (1-E)/root(E)

def residual(e,f):
    # Stable difference relative to the central mass.
    h = e-E
    da = (-2*(1-E)*h+h*h)/(R*(root(e)+root(E)))
    diff = da-(f-F)/R
    return -R*diff*(z+diff/2)

def tangent_residual(h):
    a,x = root(E),1/R
    diff = x*(1-x)*h*h/(a*(a*root(E+h)+a*a-x*(1-E)*h))
    return -R*diff*(z+diff/2)

def run(m):
    n = 2*m+1
    d = .1/m
    w = k*d
    eta = .1/sqrt(m)
    inside = []
    for i in range(-m,m+1):
        e = E+i*d
        y = (R*(root(e)-z)-F)/w
        j = floor(y+.5)
        if abs(j)<=m and abs(y-j)<=eta:
            inside.append((i,j))
        if m<=32:
            assert [b for b in range(-m,m+1) if abs(b-y)<=eta]==(
                [j] if abs(j)<=m and abs(y-j)<=eta else [])
        assert abs(residual(e,R*(root(e)-z)))<1e-14
    assert len(set(j for _,j in inside))==len(inside)
    # Uniform superposition over retained pairs. Fourier vectors give optimal
    # success equal to the occupied fraction, independent of the rung pattern.
    if m<=32:
        for _,a in inside:
            for _,b in inside:
                val=sum(exp(2j*pi*(a-b)*s/n) for s in range(n))/n
                assert abs(val-int(a==b))<1e-12
    vals = []
    for power in (1,2,3):
        d = .1/m**power
        w = k*d
        phases = [2*pi*tangent_residual(i*d)/w for i in range(-m,m+1)]
        if m<=32:
            for i,v in enumerate(phases,-m):
                e,f = E+i*d,F-i*w
                direct=e-e*e/2+root(e)*f-f*f/(2*R)-R*(1-z*z)/2
                assert abs(direct-v*w/(2*pi))<1e-14
        vals.append(max(map(abs,phases)))
    return len(inside),vals

if __name__=='__main__':
    print('levels near_pairs fraction phase_d1 phase_d2 phase_d3')
    for m in (8,16,32,64,128,256,512,1024):
        count,v = run(m)
        print(2*m+1,count,f'{count/(2*m+1):.6f}',*(f'{t:.7f}' for t in v))
        assert .12 < v[1] < .4 and v[2]<.4/m
