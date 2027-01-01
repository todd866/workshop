"""A local reader with replenished samples and a destructive control."""
from fractions import Fraction as Q
from random import Random
from verify_transfer_write import groups, offers, releases, base, N


def weight(e):
    return Q(16,35*5**(-1-e)) if e<0 else Q(2,7*3**e)


def compare(n):
    # Truncate only the position distribution. Integer weights and exact laws.
    radius = 48
    scale = 35*15**radius
    pos = []
    for e in range(-radius,radius+1):
        assert weight(e)*scale == int(weight(e)*scale)
        pos.append((e,int(weight(e)*scale)))
        right = Q(5,16) if e<0 else Q(1,6)
        left = Q(1,16) if e+1<0 else Q(1,2)
        assert weight(e)*right == weight(e+1)*left
    mass = sum(w for _,w in pos)
    assert 1-Q(mass,scale) < Q(1,10**22)
    dist = releases(n)
    den = mass*16**n
    laws = {}
    for d in set(offers):
        out = [0]*(n+1)
        for e,w in pos:
            j = min(n,max(0,base+d-max(0,min(N-1,base+e)-n)))
            out = [x+w*y for x,y in zip(out,dist[j])]
        assert sum(out)==den
        laws[d] = out
    pair = Q(sum(map(max,laws[-88],laws[115])),2*den)
    gain = 0
    for group in groups.values():
        net = [sum(-2*d*laws[d][k] for d in group) for k in range(n+1)]
        gain += sum(max(0,x) for x in net)-max(0,sum(net))
    print("width, paired accuracy, gain",n,float(pair),float(Q(gain,115*400*den)))


for n in (1,4,16,32,64):
    compare(n)


def walk(seed,reset):
    rng = Random(seed)
    probe = 0
    fresh = set(range(64))
    for _ in range(2000):
        if rng.randrange(16) < (1 if probe in fresh else 8):
            if not reset:
                fresh.add(probe)
            probe = max(0,probe-1)
        elif rng.randrange(3)==0:
            probe = min(127,probe+1)
    return probe,len(fresh)


for reset in (True,False):
    outcomes = [walk(i,reset) for i in range(256)]
    print("reset, within four of 64, mean fresh",reset,
          sum(abs(p-64)<=4 for p,_ in outcomes),sum(f for _,f in outcomes)/256)
