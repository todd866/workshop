"""Recheck the contact rules, timing conventions and population law of KIT_BRAID.md."""
from collections import deque
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb

from kit_dock import cycle, TAGS
from kit_load import one

if not __debug__:
    raise RuntimeError("Enable assertions")


def varied(bits):
    transitions = {a != b for a, b in zip(bits, bits[1:]+bits[:1])}
    return len(transitions) == 2


def contact(bits):
    return tuple(2*a+b for a, b in zip(bits, bits[1:]+bits[:1]))


X, Y = (0, 1, 0, 0), (0, 2, 4, 0)
LOAD = ((2, 1), (5, 2))


def mobile(row, types, q, k):
    return all(len({(row[i]-n*k) % q >= k for i in types}) == 2 for n in range(q))


def tables():
    counts = []
    for q, k in LOAD:
        hits = 0
        for row in product(range(q), repeat=4):
            fits = all(mobile(row, (1,2,c), q, k) for c in (0,3))
            hits += fits
            if q == 5:
                assert not mobile(row, (1,2), q, k)
        counts.append(hits)
    assert counts == [10,50]
    marker = 0
    for phases in product(range(3), repeat=6):
        offsets = [(t[0]-p)%3 for t,p in zip(TAGS,phases)]
        marker += int(all(a == b for i,a in enumerate(offsets)
                          for j,b in enumerate(offsets)
                          if (TAGS[i][1]-TAGS[i][0])%3 != (TAGS[j][1]-TAGS[j][0])%3))
    assert marker == 3
    print("tables",counts,"common offsets",marker,"joint winners",marker*counts[0]*counts[1])


@cache
def next_sites(bit, a):
    # Rotate each loop's observed marker phase to zero. The v_i below
    # are the exact autonomous moves computed from individual payments.
    k = 1+bit
    tags = (a,(a+k)%3,(a-k)%3)
    return tuple(f[2] for f in cycle(tags))


def paths(bits, anchors, output):
    # All possible interleavings after warm mounting. Index every rung
    # by the loop at its left. A private move has no rung attached.
    n = len(bits)
    choices = [next_sites(b,a) for b,a in zip(bits,anchors)]
    edges = tuple((0, 7, (v,q-1-v)) for code in contact(output)
                  for v,q in ((X[code],2),(Y[code],5)))
    start = ((0,)*n,edges)
    queue = deque([start])
    depth = {start:0}
    terminal = repeated = 0
    while queue:
        state = queue.popleft()
        pos, edges = state
        moved = False
        for i in range(n):
            v = choices[i][pos[i]]
            new = list(edges)
            if v < 2:
                for side in (0,1):
                    j = 2*((i-side)%n)+v
                    new[j], _ = one(edges[j], side, LOAD[v])
                    if new[j] is None:
                        break
                else:
                    j = -1
                if j >= 0:
                    continue
            moved = True
            y = (pos[:i]+((pos[i]+1)%9,)+pos[i+1:],tuple(new))
            if y in depth:
                assert depth[y] <= depth[state]+1
                repeated += depth[y] < depth[state]+1
            else:
                depth[y] = depth[state]+1
                queue.append(y)
        if not moved:
            terminal += 1
    good = len(set(anchors)) == 1 and varied(output)
    if good:
        assert not terminal and repeated
    else:
        # Without back-edges to earlier depths this is a directed acyclic graph.
        assert terminal and not repeated
        assert max(depth.values()) < 3*n*(13+n//2)
    return len(depth)


def admit(bits,i):
    a,b,c,d = (bits[k%len(bits)] for k in (i-1,i,i+1,i+2))
    if a==c and b==d:
        return bits[:i]+(1-b,)+bits[i+1:]
    return bits


def checks():
    counts = []
    for n in range(3,12):
        live = 0
        for bits in product(range(2),repeat=n):
            types = contact(bits)
            ok = mobile(X,types,2,1) and mobile(Y,types,5,2)
            assert ok == varied(bits)
            live += ok
            # Any first operation works on an exceptional ring.
            # After that, every allowed operation preserves success.
            assert all(varied(admit(bits,i)) for i in range(n))
        assert live == 2**n - 2 - 2*(n%2 == 0)
        counts.append(live)
    print("mobile word counts N=3..11",counts)
    for t in TAGS:
        frames = cycle(t)
        for cut in range(9):
            for p in range(3):
                hits = [k for k in range(9) if frames[(cut+k)%9][0]==(p,)*3]
                assert len(hits)==1
                assert frames[(cut+hits[0])%9][1][0][2][0]==(t[0]-p)%3
    nodes = runs = 0
    for n in (3,4):
        for bits in product(range(2),repeat=n):
            for a in (product(range(3),repeat=n) if n==3 else ((k,)*n for k in range(3))):
                nodes += paths(bits,a,bits)
                runs += 1
            if not varied(bits):
                for i in range(n):
                    nodes += paths(bits,(0,)*n,admit(bits,i))
                    runs += 1
    print("asynchronous graphs",runs,"states including multiplicity",nodes)


def survival(n,p):
    return 1-p**(n-1)-(0 if n%2 else p**(n//2-1)*(1-p)**(n//2))


def population():
    b = Q(5,6)
    for n in range(3,13):
        hist = [0]*(n+1)
        for bits in product(range(2),repeat=n):
            if varied(bits):
                hist[sum(bits)] += 1
        for k in range(1,n):
            assert hist[k] == comb(n,k)-2*(2*k==n)
        prev = Q(0)
        for i in range(1,40):
            p = Q(i,40)
            q = 1-p
            a = sum(hist[k]*p**k*q**(n-k)*k for k in range(n+1))
            z = sum(hist[k]*p**k*q**(n-k)*(n-k) for k in range(n+1))
            assert a == n*p*survival(n,p) and z == n*q*survival(n,q)
            update = b*a/(b*a+z)
            assert update > prev
            prev = update
            if n==3:
                assert update == 5*(1+p)/(17-p)
    for n in (3,4,10,100,1000):
        lo,hi = 0.,0.5
        for _ in range(58):
            p = (lo+hi)/2
            if float(b)*survival(n,p) > survival(n,1-p):
                lo = p
            else:
                hi = p
        print(n,"equilibrium fraction",format(p,".9f"),"expected count",format(n*p,".7f"))


if __name__ == "__main__":
    tables()
    checks()
    population()
