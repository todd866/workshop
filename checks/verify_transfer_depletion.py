"""Enumerate same-slot interference exactly, stopping only at nonpositive gain."""
from fractions import Fraction as Q
from itertools import product


def winners(slots):
    # Denominator for a rival's address and retention coin.
    den = 10*slots
    z = x = y = 1
    ok = []
    for n in range(1, 10001):
        # 50*z times probabilities, summing over both contacts.
        d = 9*(2*z-x)+4*(2*z-y)
        f = 12*(2*z-x-y)
        free = 20*(384*26+480*24)*z
        scores = {}
        for alarm, quiet in product((False, True), repeat=2):
            da, fa = (420,441) if alarm else (384,480)
            dq, fq = (420,441) if quiet else (384,480)
            scores[alarm,quiet] = (19*(d*da+f*fa) +
                                    20*((26*z-d)*dq+(24*z-f)*fq))
        advantage = scores[True,False]-free
        assert advantage == 3900*z-11952*(z-x)-13452*(z-y)
        assert all(v <= free for k,v in scores.items() if k != (True,False))
        if advantage <= 0:
            return ok, n
        if (3*n-1)*max(scores.values()) > 3*n*free:
            ok.append(n)
        z, x, y = z*den, x*(den-3), y*(den-2)
    raise AssertionError("no certified cutoff")


# Independent enumeration of the two contacts and rival withdrawals for small pools.
for slots in (1,2,3):
    for rivals in range(4):
        count = [0,0]
        for i,j in product(range(5), repeat=2):
            for events in product(range(10*slots), repeat=rivals):
                for kept in (0,1):
                    same = (i < 3) == (j < 3)
                    busy = any(e < 5 and (e < 3) == (j < 3) for e in events)
                    count[int(same)] += int(busy or (same and kept))
        a,b = [1-(1-Q(p,10*slots))**rivals for p in (3,2)]
        total = 50*(10*slots)**rivals
        assert Q(count[0],total) == Q(6,25)*(a+b)
        assert Q(count[1],total) == (9*(1+a)+4*(1+b))/50

first = next(s for s in range(1,513) if winners(s)[0])
print("first viable slot count", first)
for s in (first-1, first, 256, 512, 1024):
    ok, end = winners(s)
    if ok:
        assert ok == list(range(ok[0],ok[-1]+1))
    print(s, ok[:1], ok[-1:], "gross cutoff", end)
assert winners(256)[0] == list(range(56,116))
assert first == 226
assert winners(226)[0] == list(range(71,81))
for n in range(1,257):
    assert ((3*n-1)*Q(39,10) > Q(10752,25)) == (n >= 38)
print("256 distinct-slot controls passed")
