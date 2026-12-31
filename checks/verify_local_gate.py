"""Exact four-link dynamics. A mask specifies the four decisions
indexed by twice the idle bond state plus the next bond state."""
from collections import defaultdict
from fractions import Fraction as Q

z = Q(41801,640000)
m = 1-z/2


def play(rule, stop):
    # Rotate the state so that the unused link is always the low bit.
    dist, cost = {0: Q(1)}, Q(0)
    for n in range(1,25):
        out = defaultdict(Q)
        for held,p in dist.items():
            free = 14 & ~held
            if stop and held.bit_count() >= 3:
                free = 0
            if stop == 'serial':
                pending = {held:p}
                for bit in (2,4,8):
                    after = defaultdict(Q)
                    for h,w in pending.items():
                        if h & bit or h.bit_count() >= 3:
                            after[h] += w
                        else:
                            cost += w
                            after[h] += w/2
                            after[h|bit] += w/2
                    pending = after
                for h,w in pending.items():
                    key = 2*(h & 1) + ((h >> 1) & 1)
                    move = Q((rule >> key) & 1,4)
                    out[h] += w*(1-move)
                    out[(h>>1) | ((h&1)<<3)] += w*move
                continue
            cost += free.bit_count()*p
            for wins in range(16):
                if wins & ~free:
                    continue
                mass = p/2**free.bit_count()
                h = held | wins
                key = 2*(h & 1) + ((h >> 1) & 1)
                move = Q((rule >> key) & 1,4)
                out[h] += mass*(1-move)
                out[(h>>1) | ((h&1)<<3)] += mass*move
        dist = out
        assert sum(dist.values()) == 1
        assert cost == 2*sum(h.bit_count()*p for h,p in dist.items())
        r = sum(p for h,p in dist.items() if h.bit_count() >= 3)
        price = 4*cost*(m-r*(1-z))/(r*z*z)
        yield r,cost,price,dist.get(15,0)


if __name__ == '__main__':
    local = [list(play(i,False)) for i in range(16)]
    global_stop = [list(play(i,True)) for i in range(16)]
    serial = [list(play(i,'serial')) for i in range(16)]
    for n in range(1,25):
        row = [v[n-1] for v in local]
        for i,(r,c,f,p4) in enumerate(row):
            R,C,F,P4 = global_stop[i][n-1]
            assert R == r and c-C == 2*(p4-P4)
            rs,cs,fs,ps = serial[i][n-1]
            assert rs == r and ps == 0 and c-cs == 2*p4
            if not i & 2:
                assert r == (1-Q(1,2**n))**3 and c == 6*(1-Q(1,2**n))
            elif n >= 2:
                assert p4 >= Q(1,64) and f > 184
        if n in (4,7,8,10,12,14,15,16,20,24):
            best = min(range(16),key=lambda i: row[i][2])
            print(n, best, *(int(x[2])+1 for x in
                  (row[0],row[best],row[3],global_stop[3][n-1],serial[3][n-1])),
                  float(row[3][0]),float(row[3][1]-serial[3][n-1][1]))

    for family in (local, global_stop, serial):
        print('first round at 184 by rule', [next((i for i, v in enumerate(path,1)
              if v[2] < 184), None) for path in family])
    for n in (14,16):
        f = serial[3][n-1][2]
        assert f < 184
        print(n, 'fee per attempt must be below', float(184/f-1))
