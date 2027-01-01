"""Count complete resource histories before applying the existing population test."""
from collections import defaultdict
from itertools import product
from verify_echo_reopen import Q, events, witness, opened, closed, parity, other


def move(law, a, b):
    out = defaultdict(int)
    for (hit, trace, loc), mass in law.items():
        for dx, dy in product((0,1), repeat=2):
            dest = loc ^ dx ^ (2*dy)
            assert dest ^ dx ^ (2*dy) == loc
            out[hit,trace,dest] += mass*(b if dx else a)*(b if dy else a)
    return out


def verify(a, b, start):
    law = {(h, h ^ (loc == start), loc):1
           for h,loc in product((0,1),range(4))}
    for k in range(9):
        total = 8*(a+b)**(2*k)
        assert sum(law.values()) == total
        z = Q(a-b,a+b)**k
        for site in range(4):
            seen = defaultdict(int)
            for (h,x,loc), count in law.items():
                seen[h,x,int(loc==site)] += count
            d = (start ^ site).bit_count()
            t = (1+z)**(2-d)*(1-z)**d/16
            assert all(seen[key] == total*p for key,p in events(t))
            if d == 1:
                assert t <= Q(1,16)
        law = move(law,a,b)


def timed():
    t1,t2 = Q(1,256),Q(625,4096)
    pooled = (t1+t2)/2
    witness(pooled,100,closed,Q(1,2))
    for e in (Q(0),Q(1,10),Q(113,609),Q(1,4),Q(1,2)):
        mass = defaultdict(Q)
        for delay,t in enumerate((t1,t2)):
            for (h,x,u),p in events(t):
                for label in (0,1):
                    mass[x,u,label,h] += p*(1-e if delay==label else e)/2
        assert sum(mass.values()) == 1
        # Minimise over both actions independently at every reading.
        err = sum(min(mass[x,u,l,0],mass[x,u,l,1])
                  for x,u,l in product((0,1), repeat=3))
        assert 10*(Q(1,4)-err) == max(0,10*(113-609*e)/4096)


if __name__ == '__main__':
    for a in range(9):
        for start in range(4):
            verify(a,8-a,start)
    print('1296 resource laws checked')
    timed()
    for k in (1,2,3,4):
        z = Q(-3,4)**k
        t = (1+z)**2/16
        witness(t,100,opened if k == 2 else closed,Q(1,2))
        if k == 2:
            witness(t,100,other,Q(1,2))
    verify(15,1,0)
    witness(Q(15,16)**2/4,100,parity,Q(1,2))
