"""Finite tests for ClockSeed. Python 3.10+, exact arithmetic only in checks."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod

SIGNS = (-1, 1)


def rotor_and_gate():
    periods = (3, 5, 7, 11, 13)
    P = prod(periods)
    hits = [m for m in range(2*P) if all((2*m+1) % p == 0 for p in periods)]
    assert hits == [7507, 22522]
    assert 2**13 <= P < 2**14
    print("Period", P, "first two returns", hits, "perfect copy ceiling", P.bit_length()-1)
    for n in range(2, 9):
        for parent in SIGNS:
            seen = set()
            for v in product(SIGNS, repeat=n):
                masks, z = v[:-1], v[-1]
                out = masks + (z * prod(masks) * parent,)
                assert prod(out) == z*parent
                assert out[-1]*prod(out[:-1])*parent == z
                seen.add(out)
            assert len(seen) == 2**n
        for bit in SIGNS:
            words = [v for v in product(SIGNS, repeat=n) if prod(v)==bit]
            for j in range(n):
                assert len({v[:j]+v[j+1:] for v in words}) == len(words) == 2**(n-1)
    print("All gate inverses and proper-subset controls, block sizes 2..8, passed.")


def combine(dist, q, theta):
    # dist is the unconditional law of the posterior mean at a child.
    branches = defaultdict(F)
    branches[F(0)] += 1-q
    for x, p in dist.items():
        branches[x*theta] += q*p
    out = defaultdict(F)
    for (m, p), (n, w) in product(branches.items(), repeat=2):
        if p*w and 1+m*n:
            out[(m+n)/(1+m*n)] += p*w*(1+m*n)
    assert sum(out.values()) == 1 and all(out.get(-m)==p for m,p in out.items())
    return out


def labelled(q, theta, depth):
    # Independent enumeration. Keep the ordered open subtree and the
    # terminal signs, sum over all unobserved intermediate signs.
    laws = {s:{s:F(1)} for s in SIGNS}
    for _ in range(depth):
        nxt = {}
        for root in SIGNS:
            child = defaultdict(F)
            child[None] = 1-q
            for sign in SIGNS:
                for word, p in laws[sign].items():
                    child[word] += q*(1+theta*root*sign)*p/2
            nxt[root] = {(x,y):a*b for x,a in child.items()
                         for y,b in child.items() if a*b}
        laws = nxt
    ans = defaultdict(F)
    for w in laws[1].keys() | laws[-1].keys():
        u, v = (laws[s].get(w, F(0)) for s in SIGNS)
        ans[(v-u)/(u+v)] += (u+v)/2
    return ans


def run(q, t):
    dist = {F(1):F(1,2), F(-1):F(1,2)}
    k = q*t*t
    x, s = F(1), F(1)
    for n in range(1,5):
        old = x
        dist = combine(dist,q,t)
        if n <= 2:
            assert dist == labelled(q,t,n)
        s = 1-(1-q*s)**2
        x = sum(p*m*m for m,p in dist.items())
        assert 0 <= x <= s <= 1
        assert 2*k*old/(1+k*old) <= x <= 2*k*old-(k*old)**2
        if 2*k == 1:
            assert F(2,n+2) <= x <= F(4,n+4)
        elif 2*k > 1:
            assert x >= (2*k-1)/k
        else:
            assert x <= (2*k)**n
    print(f"q={str(q):>3}, theta={str(t):>4}, 2k={str(2*k):>7}, "
          f"depth 4 survival={float(s):.6f}, memory={float(x):.6f}")


def binding(w):
    # Energies measured relative to the unbound sector, transfer gap=1.
    for parent in SIGNS:
        states = [(False,s,0,0,0) for s in SIGNS] + [(True,-parent,0,0,0)]
        states += [(True,parent,j,-1,1) for j in range(w)]
        assert len(set(states)) == len(states) == w+3
        forward = {("ready",j):("out",s) for j,s in enumerate(states)}
        exchange = dict(forward)
        exchange.update({y:x for x,y in forward.items()})
        assert len(exchange) == 2*(w+3)
        assert all(exchange[exchange[k]] == k for k in exchange)
        assert all(a+b == 0 for _,_,_,a,b in states)
        signs = [s*parent for linked,s,*_ in states if linked]
        q,theta = F(len(signs),len(states)), F(sum(signs),len(signs))
        assert q == F(w+1,w+3) and theta == F(w-1,w+1)
        assert (2*q > 1) == (w>1)
        assert (2*q*theta**2 > 1) == (w>=9)
    return q,theta


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so checks remain active")
    rotor_and_gate()
    for w in range(1,101):
        values = binding(w)
        if w in (8,9):
            run(*values)
    print("All 100 binding state counts and gate permutations passed.")
    for a,b in [(F(3,4),F(4,5)),(F(3,4),F(9,10)),(F(8,9),F(3,4)),
                (F(1,2),F(1)),(F(1),F(0)),(F(1),F(1)),(F(0),F(1))]:
        run(a,b)
