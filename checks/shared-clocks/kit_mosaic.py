"""Exact checks for KitMosaic. Python 3.11+, standard library only."""
from fractions import Fraction as F
from functools import cache
from itertools import product, permutations
from math import comb


def choices(s):
    return [j for j in range(1,len(s)) if s[j-1] != s[j]]


def update(s, j, bit):
    assert s[j-1] != s[j]
    return s[:j-1]+(bit,bit)+s[j+1:]


def radius(s, i, r):
    block = s[max(0,i-r):i+r]
    return sum(block)*(len(block)-sum(block))


@cache
def potential(s, i):
    n = len(s)
    return sum(F(radius(s, i, r), r*(r+1)) for r in range(1,n)) + F(radius(s,i,n),n)


def check_drift():
    count = 0
    for n in range(2,10):
        for s in product(range(2),repeat=n):
            for i in range(1,n):
                v = potential(s,i)
                assert 0 <= v <= F(5*n,4)
                for j in choices(s):
                    a,b = (update(s,j,bit) for bit in (0,1))
                    assert sorted([sum(a),sum(b)]) == [sum(s)-1,sum(s)+1]
                    drop = v - (potential(a,i)+potential(b,i))/2
                    h = abs(i-j)
                    if h == 0:
                        assert drop == 1
                    else:
                        assert drop >= F(1,2*h*(h+1))
                    count += 1
    print(count, "conditional drifts")


def envelope(n,i,k,j):
    # Uniform bound on each coefficient difference, summing over radii.
    m = abs(i-k)
    out = F(0)
    for r in range(1,n+1):
        u,v = abs(i-j), abs(k-j)
        if u > r and v > r:
            continue
        w = F(1,r*(r+1)) if r < n else F(1,n)
        out += w*(min(2*m,4*r) if u < r and v < r else 4*r)
    return out


def check_noise():
    count = 0
    for n in range(3,9):
        for i in range(1,n):
            for k in range(i+1,n):
                bound = [envelope(n,i,k,j) for j in range(n)]
                for s in product(range(2),repeat=n):
                    for j in choices(s):
                        a,b = (update(s,j,bit) for bit in (0,1))
                        z = potential(a,i)-potential(b,i)-potential(a,k)+potential(b,k)
                        assert abs(z) <= 2*bound[j]
                        count += 1
    print(count, "noise differences")


@cache
def optimal(s, left):
    edges = choices(s)
    if not edges:
        return F(1), F(1)
    actions = []
    for j in edges:
        if left[j-1] == 0:
            actions.append((F(0),F(0)))
            continue
        rest = list(left)
        rest[j-1] -= 1
        a,b = (optimal(update(s,j,bit),tuple(rest)) for bit in (0,1))
        actions.append(tuple((x+y)/2 for x,y in zip(a,b,strict=True)))
    return min(x for x,_ in actions),max(y for _,y in actions)


def scheduled(s, cap, order):
    # Repeat this order of contacts. Skip matches. It is fair.
    @cache
    def visit(row,left,phase):
        active = choices(row)
        if not active:
            return F(1)
        while order[phase] not in active:
            phase = (phase+1)%len(order)
        j = order[phase]
        if left[j-1] == 0:
            return F(0)
        rem = list(left)
        rem[j-1] -= 1
        return sum(visit(update(row,j,bit),tuple(rem),(phase+1)%len(order))
                   for bit in (0,1))/2
    return visit(s,(cap,)*(len(s)-1),0)


def parity(pool):
    cost = {o: p*256 for p,o in pool}
    def seq(a):
        if len(a) == 8:
            yield a
            return
        for i in range(1,5):
            if a.count(i) < 2:
                yield from seq(a+[i])
    best = []
    for a in seq([]):
        s = [0,0]
        for z in product(range(2),repeat=4):
            o = tuple(sorted(range(1,5),key=lambda i: a.index(i) if z[i-1]==0 else 7-a[::-1].index(i)))
            s[sum(z)%2] += cost[o]
        best.append((abs(s[0]-s[1]),s,a))
    assert len(best) == 2520
    delta, totals, word = max(best)
    assert (delta, totals, word) == (2,[1040,1042],[3,4,2,3,4,1,2,1])
    assert not any(min(s)<1024<max(s) for _,s,_ in best)
    from collections import Counter
    tapes = [[z for z in product(range(2),repeat=4) if sum(z)%2 == p] for p in (0,1)]
    for drop in range(4):
        for pop in tapes:
            assert Counter(z[:drop]+z[drop+1:] for z in pop) == Counter(product(range(2),repeat=3))
    for p, pop in enumerate(tapes):
        prob = F(0)
        for z in pop:
            chosen = [word.index(i) if not z[i-1] else 7-word[::-1].index(i)
                      for i in range(1,5)]
            o = tuple(sorted(range(1,5), key=lambda i: chosen[i-1]))
            prob += brute(o)/8
        assert prob == F(2080+4*p,4096)
        assert (5*(prob-F(3,32)) > 6*F(1415,4096)) == bool(p)
    print("parity",len(best),"slot patterns, max probability gap",delta/2048)

def schedule_checks():
    for n in (4,5,6):
        for cap in (1,2,3):
            lo,hi = F(0),F(0)
            for s in product(range(2),repeat=n):
                a,b = optimal(s,(cap,)*(n-1))
                assert a <= b
                lo += a
                hi += b
            print("iid",n,cap,lo/2**n,hi/2**n)
            optimal.cache_clear()
    for n,cap in [(4,1),(5,2)]:
        diffs = []
        for s in product(range(2),repeat=n):
            lo,hi = optimal(s,(cap,)*(n-1))
            vals = [(scheduled(s,cap,o),o) for o in permutations(range(1,n))]
            assert lo <= min(vals)[0] <= max(vals)[0] <= hi
            diffs.append((max(vals)[0]-min(vals)[0],s,min(vals),max(vals),lo,hi))
            if s == (0,1,0,1):
                assert lo == hi == F(1,2)
                assert all(v == F(1,2) for v,_ in vals)
        if n == 4:
            assert scheduled((1,1,0,1),1,(1,3,2)) == F(5,8)
            assert scheduled((1,1,0,1),1,(2,3,1)) == F(3,4)
        print("spread",n,cap,max(diffs))
    for n,cap in [(5,1),(4,1)]:
        pool = [(sum(scheduled(s,cap,o) for s in product(range(2),repeat=n))/2**n,o)
                for o in permutations(range(1,n))]
        print("fixed iid",n,min(pool),max(pool),sum(p for p,_ in pool)/len(pool))
        if n == 5:
            assert min(pool)[0] == F(125,256) and max(pool)[0] == F(131,256)
            parity(pool)
            for p,o in pool:
                assert brute(o) == p
            # Robust to offset jitter. Nonrepeating choices can realise
            # the same finite trace so long as the first five cycles agree.
            for o in [(1,2,4,3),(3,4,2,1)]:
                events = sorted((F(i+1,5)+k*(1+F(j,500)),j)
                                for i,j in enumerate(o) for k in range(5))
                assert tuple(j for _,j in events) == o*5
                assert min(v[0]-u[0] for u,v in zip(events,events[1:])) > F(1,10)


def brute(order):
    # Independent tape per seam. Try all 32 initial rows and 16 tapes.
    # Both ends of a contact copy the same binary value. A second use
    # makes the seam fail permanently, even on a final step to consensus.
    total = 0
    for row in product(range(2), repeat=5):
        for tape in product(range(2),repeat=4):
            s = list(row)
            used = set()
            for j in order*5:
                if s[j] == s[j-1]:
                    continue
                if j in used:
                    break
                used.add(j)
                s[j] = s[j-1] = tape[j-1]
            else:
                assert len(set(s)) == 1
                total += 1
    return F(total,512)


def selection():
    n,b = 64,72
    k = 8*160
    assert 4*k+1 <= b*b and b*comb(2*k,k) >= 4**k
    assert 2**6 <= b < 2**7
    failure = (n-1)*F(1,2)**8
    refocus = F(1,n)+F(4*(n-1)*6,n*n)
    mixed = F(1,2**(n//2-1))
    assert 1-failure-mixed > F(1,2) > refocus
    print("uniform certificate",1-failure,refocus,mixed)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    schedule_checks()
    selection()
    check_drift()
    check_noise()
