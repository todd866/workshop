"""Exact finite Fock control for CLOCK_PULSES.md, Python 3 standard library.

Unnormalised Bargmann monomials have norm squared prod_i n_i!.
Annihilation differentiates. Creation multiplies by the variable.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod

R = (2, -1, -2, 1)
MAX = 12


def weight(a):
    return prod(map(factorial, a))


def pair(f, g):
    return sum((value*g[a]*weight(a) for a, value in f.items() if a in g), F(0))


def states(cap, momentum):
    for a in product(range(cap+1), repeat=4):
        if sum(a) <= cap and sum(x*y for x, y in zip(a, R)) == momentum:
            yield a


def sector(cap, momentum):
    return sum((F(1, weight(a)) for a in states(cap, momentum)), F(0))


def prepare(i, j, s, t):
    # Even modes occupy axis i, odd modes axis j. Coherent amplitudes are +/-1.
    f = {}
    for a in states(MAX, 0):
        p = [0]*8
        for b, k in enumerate(a):
            p[2*b+(j if b % 2 else i)] = k
        f[tuple(p)] = F(s**(a[0]+a[2])*t**(a[1]+a[3]), weight(a))
    return f


def act(f, *terms):
    out = {}
    for term in terms:
        for a, c in f.items():
            p = list(a)
            for idx, step in term:
                if step == -1:
                    c *= p[idx]
                p[idx] += step
            if c:
                k = tuple(p)
                out[k] = out.get(k, 0)+c
    return {key: v for key, v in out.items() if v}


def S(f, step):
    return act(f, *(( (i,step), (i+2,step) ) for i in range(2)))


def moments(f):
    # Real coefficient states. Other quadratic moments follow by adjoints and CCR.
    a = [act(f, ((i,-1),)) for i in range(8)]
    return ([pair(f, x) for x in a]+
            [pair(x, y) for x in a for y in a]+
            [pair(f, act(x, ((j,-1),))) for x in a for j in range(8)])


def projected_zero(f, i):
    """Resolve each fixed-occupation block before adding the components."""
    proj = {}
    for a, c in f.items():
        n, m = a[i], a[i+2]
        for j in range(min(n,m)+1):
            p = list(a)
            for off in (0,2):
                p[off+i] -= j
                p[off+1-i] += j
            assert tuple(p) not in proj
            proj[tuple(p)] = c*F((-1)**j*comb(n,j)*comb(m,j), comb(n+m,n))
    assert not S(proj,-1)
    assert pair(proj,f) == pair(proj,proj)
    return pair(proj,proj)


def main():
    z = sector(MAX,0)
    mean = sector(MAX-2,-1)
    second = (sector(MAX-4,-2)+sector(MAX-3,-3)+sector(MAX-3,0)+2*mean)
    miss = sum(F(1,weight(a)*comb(a[0]+a[1],a[0])) for a in states(MAX,0))
    laws = []
    for parallel in (False, True):
        group = []
        for i,s,t in product((0,1), (1,-1), (1,-1)):
            f = prepare(i, i if parallel else 1-i, s, t)
            assert pair(f,f)==z
            # Ensemble contains both signs of every odd-degree expectation.
            rev = prepare(i, i if parallel else 1-i, -s, -t)
            assert all(rev[a]==(-1)**sum(a)*v for a,v in f.items())
            group.append(moments(f))
            sf = S(f,-1)
            qf = S(sf,1)
            if parallel:
                assert pair(f,qf)==mean
                assert pair(qf,qf)==second
                assert projected_zero(f,i)==miss
            else:
                assert not sf and not qf
        laws.append([sum(v)/(8*z) for v in zip(*group)])
    assert laws[0]==laws[1]
    print(f"16 projected states, occupation cap {MAX}, {len(laws[0])} matched moments")
    print("Odd moments cancel under sign reversal. Orthogonal pair response is zero.")
    print("Parallel mean",mean/z,"second moment",second/z,"zero probability",miss/z)
    print("Conditional zero probability with five quanta per selected mode",F(1,comb(10,5)))


if __name__ == "__main__":
    main()
