"""Test family movement and correlated repair at fixed marginal movement."""
from verify_sharing_entry import Q, matrices, lcm, faster, certify


def test(mats, split, shared):
    P,S,T = mats
    # Enumerate both moving, neither moving and either sibling going alone.
    weights = ((1-split)/2,split/2,split/2,(1-split)/2)
    assert sum(weights) == 1 and weights[1]+weights[3] == weights[2]+weights[3] == Q(1,2)
    def column(p,s,t):
        assert s > p-t
        resident = rare = outsider = Q(0)
        for moves,prob in enumerate(weights):
            intact = moves in (0,3)
            pair = shared*s+(1-shared)*p if intact else p
            resident += prob*pair
            rare += prob*(pair if intact else p-t)
            outsider += prob*(s if intact else s+t)
        assert resident == p+(1-split)*shared*(s-p)
        assert rare == resident-split*t and outsider == s+split*t
        return resident,rare,outsider,s
    M = list(zip(*(column(*row) for row in zip(P,S,T))))
    den = lcm(*(x.denominator for mat in M for x in mat))
    resident,rare,outsider,solo = [tuple(int(x*den) for x in mat) for mat in M]
    if not split and shared == 1:
        assert resident == rare == outsider == solo
        return 'tie'
    def wins(a,b):
        out = faster(a,b)
        certify(a,b) if out else certify(b,a)
        return out
    return wins(rare,solo),wins(outsider,resident)


for delta in (Q(0),Q(2,10000000)):
    mats = matrices(delta)
    for split in (Q(0),Q(1,5000000),Q(35,100000000),Q(1,2)):
        for shared in (Q(0),Q(1,2),Q(1)):
            result = test(mats,split,shared)
            if not split:
                assert result == ('tie' if shared == 1 else (True,False))
            else:
                enters = shared == 0 and (split == Q(1,5000000) or
                         (split == Q(35,100000000) and delta > 0))
                assert result == (enters,not enters)
            print(float(delta),float(split),float(shared),result)
