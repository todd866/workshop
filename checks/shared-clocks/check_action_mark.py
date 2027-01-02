"""Check the marker algebra independently of the continuous spectral construction."""
from cmath import exp
from math import cos, pi, sqrt, fsum
from random import Random


def test(seed):
    rng = Random(seed)
    a = rng.uniform(.2, 1.98)*pi
    L = rng.uniform(.1, 1)
    phases = [a*rng.random() for _ in range(9)]
    # Two-dimensional pointer with angle L times the branch phase.
    gaps = [x-y for x in phases for y in phases]
    D = [fsum((1-cos(L*x))*cos(k*x) for x in gaps)/len(gaps) for k in range(96)]
    C = (pi*L/(1-a/(2*pi)))**2/2
    for n in (2, 4, 8, 16, 32, 64, 96):
        B = n*D[0]+2*fsum((n-k)*D[k] for k in range(1,n))
        direct = fsum((1-cos(L*x))*abs(sum(exp(1j*k*x) for k in range(n)))**2
                      for x in gaps)/len(gaps)
        assert abs(B-direct) < 1e-9 and B <= C+1e-10
        assert D[0] <= C/n+(n-1)*max(map(abs, D[1:n]))+1e-10


def contrast(t, weight, size):
    # Two bands with distinct delay labels. The first is an atom here.
    a = 1-weight
    b = weight*sum(exp(-1j*t*(3*pi+2*pi*j/size)) for j in range(size))/size
    return abs(a+b)**2-(a*a+abs(b)**2)


if __name__ == "__main__":
    for seed in range(128):
        test(seed)
    for size in (8, 16, 32, 64, 128):
        assert abs(contrast(0, .25, size)-.375) < 1e-12
        for k in range(1, size):
            assert abs(contrast(k, .25, size)) < 1e-12
        assert abs(contrast(.5, .25, size)) > .23
        assert abs(contrast(size, .25, size)) > .37
    for i in range(1, 100):
        N, P = sqrt(1-i/200), sqrt(1-i/300)
        assert abs(2/N-2/P-2*(i/200-i/300)/(N*P*(N+P))) < 1e-12
    print("896 window checks, 243 positive-tick cancellations, 99 delay checks")
    print("finite band contrast at 0, 1/2, 1, 128:",
          [contrast(t, .25, 128) for t in (0, .5, 1, 128)])
