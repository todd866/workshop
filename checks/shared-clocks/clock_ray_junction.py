"""Python 3.10+, standard library, assertions enabled. See CLOCK_RAY_JUNCTION.md."""
from itertools import product
from math import sqrt, fsum, prod, pi, gamma
from fractions import Fraction as Q


def signs(n):
    # Unnormalised rows. Normalisation is sqrt(n).
    a = [[1]]
    while len(a) < n:
        a = [[(-1 if j == k else 1)*x for j in range(4) for x in row]
             for k in range(4) for row in a]
    return a


def count(n):
    H = signs(n)
    assert len(H) == n
    for i,row in enumerate(H):
        for j,w in enumerate(H):
            assert sum(x*y for x,y in zip(row,w)) == n*(i == j)
    accepted = []
    for x in product((-1,1), repeat=n):
        out = [sum(a*b for a,b in zip(x,row)) for row in H]
        assert sum(t*t for t in out) == n*n
        if max(out)*10001 > 10000*n:
            assert max(out) == n and out.count(0) == n-1
            assert list(x) == H[out.index(n)]
            accepted.append(prod(x))
    assert accepted == [(-1 if n == 4 else 1)]*n
    print("ports", n, "iid", Q(n,2**n), "conditional on winning parity",
          Q(n,2**(n-1)), "other parity 0")
    # Exact row cap condition and displayed probability bounds (floats).
    e = 1/10000
    d = n-1
    c = n/2**n*sqrt(n)*pi**(d/2)/gamma(1+d/2)
    lo = sqrt(n*e/((1+e)*1.8))
    hi = sqrt(n*e/((1+e)*(1.8-25*n*e/24)))
    print("iid uniform times, lower, leading, upper",
          *(f"{v:.8g}" for v in (c*lo**d*(1-sqrt(2)*lo),
                                  c*(n*e/1.8)**(d/2), c*hi**d)))


def mix(u):
    a = sum(u)/2
    return [a-x for x in u]


def run(pattern, delays, delta, steps, size=10):
    # Site coordinates at depths j, with 4 sites per layer in each rail.
    # The physical spring across the first depth cut mixes four addresses.
    width = 8
    N = width*size
    def apply_cut(q):
        return q[:8]+[x for t in range(8,N,4) for x in mix(q[t:t+4])]

    def stiffness(x):
        z = [3*q for q in x]
        for i in range(4):
            d = .15*(x[i]-x[i+4])
            z[i] += .5*x[i]+d
            z[i+4] += .9*x[i+4]-d
        for i in (0,4):
            left, right = mix(x[i:i+4]), mix(x[i+8:i+12])
            for j in range(4):
                z[i+j] -= right[j]
                z[i+8+j] -= left[j]
        for j in range(8,N-8):
            z[j] -= x[j+8]
            z[j+8] -= x[j]
        return z

    # Prepare the incoming free superposition by its Taylor series.
    start = -.125
    q, v = [0.]*N, [0.]*N
    for j,sign in enumerate(pattern):
        t = start-sqrt(delta)*delays[j]
        a = [0.]*4
        a[j] = sign*(1+delta)/2
        term = mix(a)+[w/3 for w in mix(a)]+[0.]*(N-8)
        q = [p+y for p,y in zip(q,term)]
        for k in range(1,13):
            term = [-t*t*w/(2*k*(2*k-1)) for w in stiffness(term)]
            q = [p+y for p,y in zip(q,term)]
            v = [p+2*k*y/t for p,y in zip(v,term)]

    def energy(z):
        x = z[:N]
        return (fsum(a*b for a,b in zip(x,stiffness(x)))+
                fsum(a*a for a in z[N:])+fsum(max(0,a-1)**2 for a in x[:8]))/2

    def bound(z):
        x, y = apply_cut(z[:N]), apply_cut(z[N:])
        def proj(x,i):
            return sqrt(21/1210)*fsum((-10/11)**j*(-x[8*j+i]+3*x[8*j+4+i])
                                       for j in range(size))
        return [(proj(y,i)**2+551/110*proj(x,i)**2)/2 for i in range(4)]

    def rhs(z):
        k = stiffness(z[:N])
        for i in range(8):
            k[i] += max(z[i]-1.,0.)
        return z[N:]+[-w for w in k]

    def slide(z,a,h):
        return [p+h*f for p,f in zip(z,a)]

    z = q+v
    assert abs(energy(z)-2*(1+delta)**2) < 1e-12
    assert max(bound(z)) < 1e-26 and max(z[:8]) < 1
    h = -2*start/steps
    for _ in range(steps):
        a = rhs(z)
        b = rhs(slide(z,a,h/2))
        c = rhs(slide(z,b,h/2))
        d = rhs(slide(z,c,h))
        z = [p+h*(u+2*v+2*w+y)/6 for p,u,v,w,y in zip(z,a,b,c,d)]
    assert abs(energy(z)-2*(1+delta)**2) < 2e-9 and max(z[:8]) < 1
    return bound(z)


def main():
    for n in (4,16):
        count(n)
    focus = [-1,1,1,1]
    e = .0001
    for shift in (0,.25,.5,.7,.8):
        t = [-shift,shift,-shift,shift]
        limit = (28/3267)*max(0,1-1.8*shift**2)**3
        for steps in (2048,4096):
            out = run(focus,t,e,steps)
            assert max(out[1:]) < 1e-25
            actual = out[0]/e**3
            assert abs(actual-limit) < max(.015*limit,1e-12)
        print(f"scaled delay {shift:.2f}   scaled energy {actual:.9g}   limit {limit:.9g}")
    for word in ([1]*4,[-1,-1,1,1],[1,-1,-1,-1]):
        assert max(run(word,[0]*4,e,1024)) < 1e-25
    for i,row in enumerate(signs(4)):
        out = run(row,[0]*4,e,1024)
        assert out[i] > .008*e**3 and sum(out)-out[i] < 1e-25
    print("65,552 sign words and 17 finite-chain integrations passed")


if __name__ == "__main__":
    main()
