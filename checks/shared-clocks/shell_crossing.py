"""Numerical checks for the shell fold and independent exact tag counts."""
from math import log, sqrt, isclose
from collections import defaultdict
from itertools import product


def zero(f, a, b):
    fa = f(a)
    assert fa*f(b) < 0
    for _ in range(80):
        c = (a+b)/2
        if f(c) == 0 or c in (a,b):
            return c
        if f(c)*fa > 0:
            a = c
        else:
            b = c
    return (a+b)/2


def experiment():
    S,v,L = .76,.006,2.
    T = lambda y: (S+v*y)*(1+log(y)/(1+y))
    c = zero(lambda y: (2*y-1)*log(y)-3*(y+1), 2.,10.)
    print(f'critical y={c:.10f}, critical escaping fraction={1/(c*(2*c+1)):.12f}')
    h = lambda y: v*((1+y)**2+1+y+log(y))+S*(1+1/y-log(y))
    m = (sqrt(1+8*S/v)-1)/4
    assert h(m)<0
    lo,hi = 4*T(zero(h,m,32)),4*T(zero(h,1,m))
    assert lo < 4 < hi
    print(f'three-history window {lo:.10f} < D < {hi:.10f}')
    times = []
    for left,right in [(2,4),(4,8),(8,32)]:
        y = zero(lambda y: T(y)-1, left, right)
        a = (S+v*y)/(1+y)
        b = S-a
        r = 2*a*(1+y)
        # Reconstruct both energies from the original crossing and check time.
        u = b/(1-2*a/r)
        assert L>r>2*S>2*a>0 and b>0
        assert abs(u-(S-v))<2e-14
        assert abs(2*r+4*a*log(r/(2*a)-1)-4)<2e-14
        assert abs(r*(r-2*S)-(r-2*u)*(r-2*a))<2e-14
        # The static clock is in the total-mass wedge between shell passages.
        star = lambda x: x+2*S*log(x/(2*S)-1)
        t = 2*sqrt(1-2*S/L)*(star(L)-star(r))
        times.append(t)
        print(f'y={y:.10f}  a={a:.10f}  b={b:.10f}  r={r:.10f}  proper gap={t:.10f}')
    assert times[0]>times[1]>times[2]>0


def tags(n):
    groups = defaultdict(set)
    for i,j in product(range(n+1), repeat=2):
        s = i+j
        groups[s, i*i-i*s, j**3-j*s*s].add((i,j))
    paired = [g for g in groups.values() if len(g)>1]
    assert len(paired)==n
    for j in range(1,n+1):
        assert groups[j,0,0]=={(0,j),(j,0)}
    # A fixed-radius shell comparison has a different complementary output.
    for i,j in product(range(n+1),repeat=2):
        q = 1.01
        r = 2.
        a = r*(1-.8*q**(-i))/2
        b = .04*q**j
        u = b/(1-2*a/r)
        v = a+b-u
        assert r>2*(a+b)
        assert isclose(u,.05*q**(i+j))
        assert isclose(v,a*(1-2*u/r))
        if i!=j:
            other = r*(1-.8*q**(-j))/2
            assert not isclose(v,other*(1-2*u/r))


if __name__ == '__main__':
    experiment()
    for n in range(1,33):
        tags(n)
    print("Separate quantum-device tags and classical companion outputs checked through n=32.")
