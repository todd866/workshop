"""Exact pushforwards of edge sources and independent assortment check."""
from collections import Counter
from fractions import Fraction as F
from itertools import product

def increments(n, mask):
    # Edge i supplies site i and, if paired, i+1. A broken edge uses two bits.
    for word in product(range(2), repeat=2*n-mask.bit_count()):
        extra = iter(word[n:])
        delta = 0
        for i, a in enumerate(word[:n]):
            b = a if mask >> i & 1 else next(extra)
            delta ^= (a << i) ^ (b << ((i+1) % n))
        yield delta

def check(n):
    full = (1 << n)-1
    for mask in range(full+1):
        counts = Counter(increments(n, mask))
        assert len(set(counts.values())) == 1
        expected = {v for v in range(full+1) if mask != full or v.bit_count()%2 == 0}
        assert counts.keys() == expected
        # Every proper projection follows by deleting any single coordinate.
        for i in range(n):
            proj = Counter()
            for v, k in counts.items():
                proj[v & ~(1<<i)] += k
            assert len(proj) == 2**(n-1) and len(set(proj.values())) == 1
        for drift in (0,1):
            units = sum(k*((v^drift).bit_count()%2)*2 for v,k in counts.items())
            assert F(units,sum(counts.values())) == (2*drift if mask == full else 1)

def select(n,p,r,c):
    w = [F(0),F(0)]
    for mates in product(range(2),repeat=n-1):
        k = sum(mates)
        mass = (1-r)*p**k*(1-p)**(n-1-k)
        for focal in range(2):
            w[focal] += mass*(1+int(k+focal==n)-c*focal)
    for focal in range(2):
        w[focal] += r*(1+focal-c*focal)
    assert w == [1,1+r+(1-r)*p**(n-1)-c]
    assert (p*w[1]/(p*w[1]+1-p)>p) == (r+(1-r)*p**(n-1)>c)

if __name__ == "__main__":
    for n in range(3,9):
        check(n)
        for p,r,c in product([F(1,100),F(1,2),F(9,10)], [0,F(1,4),1], [F(1,8),F(1,4),F(3,4)]):
            select(n,p,r,c)
    print("504 wiring masks and 162 assortment cases passed")

def storage(word,d):
    # Occupancy probabilities just before the next passive routing.
    occ = [0,0]
    gain = 0
    for arm in word:
        gain += 1-occ[arm]
        occ[arm] = 1
        occ = [q*(1-d) for q in occ]
    return gain

if __name__ == "__main__":
    for d in (F(1,10),F(1,2),F(9,10)):
        for length in range(2,12):
            best = 2+(length-2)*(1-(1-d)**2)
            for word in product(range(2),repeat=length):
                value = storage(word,d)
                alternating = all(a != b for a,b in zip(word,word[1:]))
                assert value <= best and (value == best) == alternating
    print("12276 passive schedules checked")
