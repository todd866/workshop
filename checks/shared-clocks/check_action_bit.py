"""Exact finite obstruction and a sampled positive spectrum, standard library."""
from fractions import Fraction as F
from math import cos, sin, pi, sqrt, exp, fsum, log2


def cap(q, n):
    return 1+2*sum(F(n-k, n)*(-1)**k/(1+q*k) for k in range(1,n))


def construction(q):
    # Gamma shape 1/2 via the half-normal variable z, r=exp(-q*z*z).
    # Subtract the uniform floor analytically before sampling the residual.
    p = (sqrt(1+q)-1)/(sqrt(1+q)+1)
    p = min(p, .5)
    # Mixture includes arbitrarily narrow peaks. Integrate Fourier modes
    # directly instead of using a spatial mesh near the singularity.
    z = [(i+.5)/1024 for i in range(8192)]
    w = [2*exp(-x*x)/sqrt(pi)/1024 for x in z]
    r = [exp(-q*x*x) for x in z]
    floor = fsum(t*(1-u)/(1+u) for t,u in zip(w,r))
    assert floor+1e-12 >= p and abs(sum(w)-1) < 1e-12
    for k in range(1, 33):
        signal = fsum(t*u**k for t,u in zip(w,r))
        uniform = sum(complex(cos(k*j*pi/32),sin(k*j*pi/32)) for j in range(64))/64
        for m in (1,2,8,32):
            amps = [signal]+[p/m*uniform*complex(cos(i*k),sin(i*k)) for i in range(m)]
            target = 1/(1+q*k)
            assert abs(abs(sum(amps))**2-target) < 1e-12
            assert abs(sum(abs(v)**2 for v in amps)-target) < 1e-12
            entropy = -sum(v*log2(v) for v in [1-p]+[p/m]*m)
            assert abs(entropy+(1-p)*log2(1-p)+p*log2(p)-p*log2(m)) < 1e-12
    print(q, "p", p, "floor", floor)


if __name__ == "__main__":
    for q in (F(1,100), F(1,10), F(1), F(3,2), F(2), F(8), F(15)):
        for n in range(2,65):
            assert 0 < cap(q,n) <= q/2+F(1,n)
        print("64-term cap", float(cap(q,64)))
        construction(float(q))
    assert cap(F(3,2),64) < F(1,2)
