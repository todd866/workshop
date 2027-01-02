"""Rational lower certificate for the first band at q=49/20."""
from fractions import Fraction as F
from math import isqrt

S = 10**60


def root(x):
    b = isqrt(x.numerator*S*S//x.denominator)
    assert b*b*x.denominator <= x.numerator*S*S < (b+1)**2*x.denominator
    return b


def bound():
    N, steps = 48, 512
    # Moments b_j of r. Each lies in [m_j,m_j+1]/S.
    m = [root(F(20, 20+49*j)) for j in range(2*N+1)]
    # Lower and upper endpoints for twice the lost cosine coefficients.
    def shift(j,v):
        return 2*(m[j]-root(F(20,20+49*j)-v*v)-1)
    d = shift(1,F(7,25))
    e = shift(3,F(3,100))
    assert min(d,e)>0
    # For c in [i/steps,(i+1)/steps], use monotonicity of the
    # positive Poisson kernel and an upper bound for each correction.
    M = 4*steps
    den = S*M**N
    worst = 1
    for i in range(-steps,steps):
        # P = sum_{j=0}^{N-1} (3 steps + 2 i r - steps r^2)^j M^(N-1-j)
        coeff = [1]
        for j in range(1,N):
            nxt = [0]*(len(coeff)+2)
            nxt[0] = M**j
            for k,b in enumerate(coeff):
                nxt[k] += 3*steps*b
                nxt[k+1] += 2*i*b
                nxt[k+2] -= steps*b
            coeff = nxt
        # Multiply P by steps*(1-r^2), then integrate using outward rounding.
        value = steps*sum(b*(m[k]-m[k+2])-abs(b) for k,b in enumerate(coeff))
        c = F(i,steps)
        penalty = F(d,S)*(c+F(1,steps))+F(4,S)
        penalty += F(e,S)*(4*c**3-3*c+F(9,steps))+F(4,S)
        gap = F(value,den)-penalty-F(1,2)
        assert gap>0, (i,float(gap))
        worst = min(gap,worst)
    print("certified cells",2*steps,"minimum margin above half >",worst*10**7//1,"/ 10^7")


if __name__ == "__main__":
    bound()
