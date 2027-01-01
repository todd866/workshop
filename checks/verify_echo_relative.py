"""Decision gains with a fair starting phase and phase-dependent routing."""
from itertools import combinations, product
from fractions import Fraction as Q
from verify_echo_timer import share_bound


def histories(mask, update):
    # Configurations 0..3 are two-bit positions. Position zero sets the flag.
    counts = {(u,y):[0,0] for u,y in product(range(2), repeat=2)}
    for loc,r in product(range(4),range(2)):
        for tick,a in [(1,8),(2,50)]:
            for end in range(4):
                d=(end^loc).bit_count()
                y = r
                for _ in range(tick):
                    y = (update >> y) & 1
                counts[int(end==0),y][int((loc,r) in mask)] += a**(2-d)*(64-a)**d
    assert sum(map(sum,counts.values())) == 65536
    assert sum(b for a,b in counts.values()) == 16384
    return counts


def compare(mask, alternating):
    counts = histories(mask, 1 if alternating else 2)
    return 10*(Q(1,4)-Q(sum(min(row) for row in counts.values()),65536))


def triples(mask, update):
    counts = histories(mask,update)
    joint = {(h,x,u,y):counts[u,y][x^h] for h,x,u,y in product(range(2),repeat=4)}
    return [sum(m for k,m in joint.items() if k[:j]+k[j+1:] == obs)
            for j in range(4) for obs in product(range(2),repeat=3)]


def balances():
    # Bit layout from low to high: eight actions, two updates,
    # two bits for each of two reversing locations, construction.
    for prefix in range(128):
        built = prefix >> 6
        update = prefix & 3 if built else 0
        a = (prefix >> 2) & 3
        b = (prefix >> 4) & 3 if built else a
        counts = histories(((a,0),(b,1)),update)
        for actions in range(256):
            # H is fair, so for each reading X there is equal weight
            # for each starting history. A reversal changes H to 1-X.
            errors = sum(row[int(((actions >> (4*y+2*u+x)) & 1) == x)]
                         for (u,y),row in counts.items() for x in range(2))
            yield (24*16-7-80-4*built)*8192 - 10*errors


if __name__ == '__main__':
    cases = list(combinations(product(range(4),range(2)),2))
    balanced = [m for m in cases if m[0][1] != m[1][1]]
    assert len(cases)==28 and len(balanced)==16
    for mask in balanced:
        assert triples(mask,1) == triples(mask,2)
    for alternating in (False,True):
        gains = {m:compare(m,alternating) for m in cases}
        best = max(gains.values())
        restricted = max(gains[m] for m in balanced)
        if alternating:
            assert best == restricted == Q(1925,4096)
            assert {m for m in cases if gains[m]>Q(1,4)} == {
                ((0,0),(3,1)), ((0,1),(3,0))}
        else:
            assert restricted == 0 and best == Q(1125,2048)
        print('alternating',alternating,'fixed accuracy per phase',restricted,'unrestricted',best)
    w = list(balances())
    best = max(w)
    winners = {i for i,v in enumerate(w) if v == best}
    assert winners == {19818,29094}
    assert best-max(w[:16384]) == 32*(1925-1024)
    assert all(((i >> 8) & 3) == 1 for i in winners)
    for den,target in [(10000,winners),(500,set(range(16384))),(250,set(range(16384)))]:
        bound,peak,count = share_bound(den,w,target,15)
        assert bound > Q({10000:95,500:54,250:62}[den],100)
        print(den,float(bound),peak,count)
