"""Three-ring phase transfer. Python 3.10+, standard library, assertions on."""
from cmath import exp
from itertools import product
from math import pi, prod, sqrt
from random import Random


def ph(rng):
    return exp(2j*pi*rng.random())


def frequencies(n):
    # Square roots of different primes for the free entries of each row.
    primes = []
    k = 2
    while len(primes) < 3*(n-1):
        if all(k % p for p in primes if p*p <= k):
            primes.append(k)
        k += 1
    w = []
    for r in range(3):
        vals = [sqrt(p)/(8*n*sqrt(primes[-1])) for p in primes[r*(n-1):(r+1)*(n-1)]]
        vals.append(sum(vals[::2])-sum(vals[1::2]))
        assert abs(sum(vals[::2])-sum(vals[1::2])) < 1e-14
        w.extend(vals)
    assert len(set(w)) == 3*n and max(map(abs,w)) < .25
    return w


def edges(n,joined=True):
    return [(r*n+j,r*n+(j+1)%n) for r in range(3) for j in range(n)] + (
        [(j,j+r*n) for r in (1,2) for j in range(n)] if joined else [])


def solve(u,w,s,m,joined=True):
    bonds = edges(len(u)//3,joined)
    def rhs(x):
        y = [(a+.5*abs(z)**1.5)*z for z,a in zip(x,w)]
        for j,k in bonds:
            diff = x[j]-x[k]
            flux = diff*abs(diff)**1.5
            y[j] += flux
            y[k] -= flux
        return [-1j*v for v in y]
    def shift(f,h):
        return [z+h*v for z,v in zip(u,f)]
    h = s/m
    initial = sum(abs(z)**2 for z in u)
    for _ in range(m):
        a = rhs(u)
        b = rhs(shift(a,h/2))
        c = rhs(shift(b,h/2))
        d = rhs(shift(c,h))
        u = [z+h*(v+2*x+2*y+t)/6 for z,v,x,y,t in zip(u,a,b,c,d)]
    assert abs(sum(abs(z)**2 for z in u)-initial)<1e-8
    return u


def character(row):
    return prod((z if j%2==0 else z.conjugate())/abs(z) for j,z in enumerate(row))


def imprint(n,rng):
    s = 1/(1000*n)
    w = frequencies(n)
    worst = 0.
    for sign in (-1,1):
        for _ in range(12):
            z = [ph(rng) for _ in range(n-1)]
            z.append(sign*character(z))
            assert abs(character(z)-sign)<1e-12
            u = [a+s*s*ph(rng) for a in z+[0j]*(2*n)]
            v = solve(u,w,s,8)
            assert max(abs(a-b) for a,b in zip(v,solve(u,w,s,16)))<1e-11
            for r in range(3):
                rotation = ph(rng)
                row = [rotation*a+s*s*ph(rng) for a in v[r*n:(r+1)*n]]
                value = character(row)
                worst = max(worst,abs(value-sign))
                assert abs(value-sign)<.1
                moved = [a*exp(-1j*123.4*f) for a,f in zip(row,w[r*n:(r+1)*n])]
                assert abs(character(moved)-value)<1e-11
                # A frequency offset in one site causes a known phase slip.
                moved[0] *= exp(-1j*pi)
                assert abs(character(moved)+value)<1e-11
    print(f"n={n}: 24 trials x 3 rows, max invariant error {worst:.8g}")


def word_check(rng):
    n = 5
    w = [0.]*(3*n)
    alphabet = (1,1j,-1,-1j)
    for word in product(alphabet,repeat=n-1):
        u = [1,*word]+[0j]*(2*n)
        u = [z+1e-5*ph(rng) for z in u]
        for s in (.0025,.005):
            v = solve(u,w,s,8)
            for r in range(3):
                a = ph(rng)
                row = [a*z+s/25*ph(rng) for z in v[r*n:(r+1)*n]]
                observed = [z*row[0].conjugate() for z in row[1:]]
                assert tuple(min(alphabet,key=lambda b:abs(b-q)) for q in observed)==word
    assert solve([1]*n+[0j]*(2*n),w,.005,8,False)[n:]==[0j]*(2*n)
    print("All 256 anchored words decoded in three rows at both endpoints. Cut links gave silence.")


def relations(n):
    # Express the last frequency in the first n-1 independent frequencies.
    # Test short integer combinations without floating point arithmetic.
    counts = 0
    for k in product(range(-2,3),repeat=n):
        zero = all(k[j]+(-1)**j*k[-1]==0 for j in range(n-1))
        assert zero == all(k[j]==(-1)**j*k[0] for j in range(n))
        if zero and any(k):
            counts += 1
            assert all(k)
    assert counts==4
    print(f"{5**n} Fourier indices tested for n={n}, no proper-subset resonance")


if __name__ == "__main__":
    rng = Random(840)
    word_check(rng)
    for size in (4,6,8,16,32,64):
        imprint(size,rng)
    for size in (4,6,8):
        relations(size)
