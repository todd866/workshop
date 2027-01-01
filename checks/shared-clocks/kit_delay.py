"""Worst-delay work in the reversible carrier. Python 3.11+ with kit_contour.py."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import gcd, lcm
from kit_contour import graph, move

L = 1888
A = 138
P = 385
NET, FIRST = graph((2,2,2))
MOD = (5,7,11)


def period(b):
    return lcm(*(v//gcd(v,A) for v in b))


def allocations():
    ranks = {}
    for b in combinations_with_replacement(range(1,22),3):
        if sum(b) <= 23:
            ranks.setdefault(period(b),[]).append(b)
    print("unordered allocations",sum(map(len,ranks.values())))
    print("top", sorted(ranks.items(), reverse=True)[:4])
    return ranks


def masks(b):
    return tuple(tuple(int(j != 0 and j in {x*x%p for x in range(1,p)}) for j in range(p))
                 if p != 5 else (1,0,0,0,0) for p in b)


def pulse_template():
    # Walk with first tag zero at every branch. For each active site store
    # the rotor offset and whether this is its first or second child.
    a,s = FIRST
    ticks = [0,0,0]
    rows = {}
    for t in range(L):
        v,_,st = s
        if len(st[v]) == 2:
            rows[t] = tuple((ticks[i],stack[-1]) if stack else None
                            for i,stack in enumerate(st))
        out = move(NET,(1,1,1),a,s,[0,0,0])
        if len(st[v]) == 1 and out == NET[s][0]:
            ticks[v] += 1
        a,s = s,out
    assert (a,s) == FIRST and ticks == [A]*3 and len(rows) == 492
    assert all(sum(x[i] is not None for x in rows.values())==452 for i in range(3))
    return rows


def trains(rows, words):
    return {t:[1-2*(sum(w[(A*j+x[0])%len(w)]^x[1] for w,x in zip(words,row)
                          if x is not None)%2) for j in range(P)]
            for t,row in rows.items()}


def replay(X, words):
    # No phase template in this replay. Use the actual incoming port and
    # the lookup bit at each visit to order the children.
    a,s = FIRST
    p = [0]*3
    for j in range(P):
        for t in range(L):
            v,_,st=s
            if len(st[v]) == 2:
                assert X[t][j] == (-1)**sum(stack[-1] for stack in st if stack)
            else:
                assert t not in X
            lookup = [0]*3
            lookup[v] = words[v][p[v]]
            out = move(NET,(1,1,1),a,s,lookup)
            if len(st[v]) == 1 and out == NET[s][0]:
                p[v] = (p[v]+1)%len(words[v])
            a,s = s,out
        assert (a,s) == FIRST
    assert p == [0]*3


def pack(seq, shift):
    return sum(x << (shift*i) for i,x in enumerate(seq))


def profile(X):
    # Cyclic cross-correlation of P signed samples at each pair of slots.
    # Map signs to bits. Multiply two packed polynomials with 24-bit
    # coefficients. Accumulate low and high parts modulo z^P-1.
    w = 24
    mask = (1 << (w*P))-1
    assert P*len(X) < 1 << w
    blocks = []
    for t,seq in X.items():
        a = [(x+1)//2 for x in seq]
        blocks.append((t, pack(a,w), pack([a[0]]+a[:0:-1],w),sum(a)))
    cc = [0]*L
    const = [0]*L
    for u,_,rev,s in blocks:
        for v,fwd,_,t in blocks:
            z = rev*fwd
            z = (z&mask)+(z>>(w*P))
            if v < u:
                # Positive lag r+L*k crosses a boundary, contributing
                # the correlation at k+1 to the coefficient at k.
                z = (z>>w) + ((z&((1<<w)-1))<<(w*(P-1)))
            cc[v-u] += z
            const[v-u] += P-2*(s+t)
    result = [0]*(P*L)
    for r,z in enumerate(cc):
        for k in range(P):
            result[r+L*k] = 4*(z&((1<<w)-1))+const[r]
            z >>= w
        assert z == 0
    assert result[0] == P*len(X) and result[1:] == result[:0:-1]
    assert sum(result) == sum(map(sum,X.values()))**2
    return result

def check_by_distance(X, corr):
    # Independently shift the bit strings and count opposite signs.
    bits = {t: sum((v > 0) << j for j, v in enumerate(xs)) for t, xs in X.items()}
    twice = {t: z | (z << P) for t, z in bits.items()}
    mask = (1 << P) - 1
    for r in range(L):
        pairs = []
        for u, x in bits.items():
            carry, v = divmod(u + r, L)
            if v in bits:
                pairs.append((x, twice[v] >> carry))
        for k in range(P):
            dist = sum(((x ^ (y >> k)) & mask).bit_count() for x, y in pairs)
            assert corr[r + L*k] == P*len(pairs) - 2*dist


def distance(word, k):
    return sum(x != word[(i+k) % len(word)] for i, x in enumerate(word))


def experiment():
    if not __debug__:
        raise RuntimeError("Run without -O so checks are enabled")
    ranks = allocations()
    assert sum(map(len, ranks.values())) == 358
    assert sorted(ranks)[-2:] == [154, 385]
    assert ranks[385] == [MOD] and (4,7,11) in ranks[154]
    assert max(min(distance(w, 1), distance(w, 2)) for w in product((0,1), repeat=5)) == 2
    rows = pulse_template()
    optimal = masks(MOD)
    for w, h in zip(optimal, (2,4,6)):
        assert {distance(w,k) for k in range(1,len(w))} == {h}
    parity = tuple(tuple(j % 2 for j in range(p)) for p in MOD)
    for words, target, ks in [(optimal,F(226,615),[77,154,231,308]),
                              (parity,F(226,1353),[70,315])]:
        X = trains(rows,words)
        replay(X,words)
        r = profile(X)
        assert r[0] == 189420 and sum(r) == 0
        worst = max(r[1:])
        assert [d for d,c in enumerate(r) if c == worst] == [k*L for k in ks]
        assert max(r[1:154*L+1]) == worst
        assert F(r[0]-worst, 2*r[0]) == target
        if words == optimal:
            check_by_distance(X, r)
            assert worst == 50204
            assert max(c for d,c in enumerate(r) if d % L) == 20732
            assert r[100074] == r[626806] == 20732
            print("Verified all", len(r), "cyclic shifts by direct Hamming counts")
        else:
            assert worst == 126140
            assert F(r[0]-r[77*L], 2*r[0]) == F(452,615)
        print("peak", worst, "at laps", ks, "minimum fraction", target)


if __name__ == "__main__":
    experiment()
