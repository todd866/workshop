"""Independent scalar and finite-spectrum checks for CLOCK_TRANSFER.md."""
from cmath import exp
from fractions import Fraction as F
from itertools import product
from math import comb, fsum, lgamma, pi, prod, sqrt, exp as rexp

def spectrum():
    # Work from the full inverse metric, without factoring the sector phase.
    total = 0
    worst = 0.
    for N in range(2, 10):
        for C in [F(3*N, 4)+F(1, 16), F(N), 2*F(N)]:
            b = F(N, 8)
            for m in (-1, 1):
                for word in product((-1, 1), repeat=N):
                    S = sum(word)
                    G = (C*m+F(S,4))**2-(F(N*N,4)+N*b)*m*m+b*sum(n*n for n in word)
                    assert G > 0
                    v2 = F(N*N,4)+G
                    assert v2 == (C+m*F(S, 4))**2
                    angle = sqrt(v2)
                    for k in (0, 1, 17):
                        for j in (1, 2, 4):
                            measured = exp(-1j*pi*j*(2*k+1+angle))
                            reference = exp(-1j*pi*j*(1+float(C))) * prod(
                                exp(-1j*pi*j*m*n/4) for n in word)
                            worst = max(worst, abs(measured-reference))
                            total += 1
    assert worst < 3e-12
    print("Sector phases:", total, "comparisons below 3e-12")
    l = sqrt(7/48)
    r = [sqrt(.25+(1+l*n)**2+n*n) for n in (1,-1)]
    assert abs(exp(-1j*pi*(r[0]-r[1]))+1j) < 1e-14

def readout():
    # Fourier transform the full output amplitudes to the local Y basis.
    tests = 0
    for N in range(2, 8):
        terms = list(product((-1, 1), repeat=N))
        for m in (-1, 1):
            amps = {}
            for word in terms:
                v = sqrt(N**2/4+(m*N+sum(word)/4)**2-3*N**2/8+N*N/8)
                amps[word] = exp(-1j*pi*(1+v))
            for y in terms:
                amp = sum(a*prod(-1j*z for n,z in zip(word,y) if n < 0)
                          for word,a in amps.items())/(2**N)
                assert abs(abs(amp)**2-int(all(z==m for z in y))) < 1e-12
                tests += 1
    print("Full pointer probabilities:", tests, "comparisons below 1e-12")

def stress():
    # Radial Laguerre expansion, C=N, omega=1. Use recurrence, no time stepper.
    for N in (2, 3, 5, 10):
        v0 = sqrt(N*N+N/16)
        for L in (64, 1024, 16384):
            weighted = []
            worst = tail = 0.
            for j in range(N+1):
                v = N+(2*j-N)/4
                c = rexp(lgamma(1+(v+v0)/2)-(lgamma(1+v)+lgamma(1+v0))/2)
                mass, off = [c*c], []
                for k in range(L-1):
                    d = sqrt((k+1)*(k+v+1))
                    nxt = c*(k+(v-v0)/2)/d
                    off.append(2*d*c*nxt)
                    c = nxt
                    mass.append(c*c)
                K = fsum(off)
                tail = max(tail, abs(1-fsum(mass)))
                worst = max(worst, abs(K-(v*v-v0*v0)/(2*v0)))
                weighted.append(K*comb(N,j)/2**N)
            if L == 16384:
                assert tail < 1e-10 and worst < 1e-7 and abs(fsum(weighted)) < 1e-7
            print(f"N={N:2d} L={L:5d} norm defect {tail:.2e} max K error {worst:.2e} "
                  f"mean K {fsum(weighted): .2e}")

def blocks():
    cases = 0
    for N in range(1, 12):
        words = list(product((-1,1), repeat=N))
        ready = {x for x in words if prod(x)==1}
        reversed_words = {tuple(-s for s in x) for x in ready}
        assert len(ready)*2 == len(words)
        assert (ready.isdisjoint(reversed_words) if N%2 else ready==reversed_words)
        for i in range(N):
            assert len({x[:i]+x[i+1:] for x in ready}) == 2**(N-1)
        for k in range(1, N+1):
            if (N-k)%2:
                continue
            # k-1 singleton blocks and a final odd block.
            def decode(x):
                return x[:k-1] + (prod(x[k-1:]),)
            panel = [x for x in words if decode(x)==(1,)*k]
            assert len(panel)*2**k == len(words)
            out = set()
            for signs in product((-1,1), repeat=k):
                mask = signs[:-1] + (signs[-1],)*(N-k+1)
                for x in panel:
                    z = tuple(a*b for a,b in zip(mask,x))
                    assert decode(z) == signs and z not in out
                    out.add(z)
            assert len(out) == 2**N
            cases += 1
    print("Odd-block packings saturating the counting bound:", cases)
    for k in (3,10):
        for slope in (1,2):
            miss = F(1)
            for j in range(9):
                p = F(1,2**(k+slope*j))
                miss *= (1-p)**(2**j)
                if slope==1:
                    assert miss <= (1+F(1,2**k))**(-j-1)
                else:
                    assert 1-miss <= F(2,2**k)
            print(f"k={k} slope={slope} independent hit probability in 511 tries {float(1-miss):.8f}")

if __name__ == "__main__":
    spectrum()
    readout()
    stress()
    blocks()
