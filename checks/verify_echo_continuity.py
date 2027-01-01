"""Exact finite-horizon comparisons with continuous positions and phase."""
from fractions import Fraction as Q
from itertools import product


def step(i):
    phase, loc = divmod(i,4)
    for y,stay in [(1-phase,8),(phase,50)]:
        for end in range(4):
            d = (end ^ loc).bit_count()
            yield end+4*y, stay**(2-d)*(64-stay)**d


rows = [list(step(i)) for i in range(8)]


def propagate(v):
    return [sum(w*v[j] for j,w in row) for row in rows]


def timed_error(i,j):
    phase, loc = divmod(i,4)
    return int((loc == 3*phase) != (j == 0))


def gain(i,site,rule):
    # Average over the fair direction. The other reader may choose
    # a separate action at each (trace,flag). Scale by two.
    errors = 0
    for j,w in rows[i]:
        for hit in (0,1):
            x = hit ^ (i%4 == site)
            action = (rule >> (2*(j%4 == 0)+x)) & 1
            errors += w*((hit != action)-timed_error(i,j))
    return 10*errors-4096


def compare():
    assert all(sum(w for j,w in row)==8192 for row in rows)
    assert all(sum(w for row in rows for j,w in row if j==k)==8192 for k in range(8))
    one = [[gain(i,a,b) for i in range(8)] for a,b in product(range(4),range(16))]
    assert Q(min(map(sum,one)),8*2*8192)==Q(901,4096)
    lower = [0]*8
    fixed = [0]*8
    scale = 2
    for n in range(1,77):
        # Even an opponent picking the best site and rule for this
        # start and this exchange number cannot beat this envelope.
        scale *= 8192
        lower = [8192*x+min(v[i] for v in one) for i,x in enumerate(lower)]
        fixed = [8192*x+y for x,y in zip(fixed,one[16+10])]
        if n==75:
            assert fixed[0]==min(lower)<0
            print('75 fixed opponent',float(Q(fixed[0],scale)))
        if n==76:
            assert min(lower)>0 and min(map(min,one))>0
            print('76 scheduled opponents',float(Q(min(lower),scale)))
        one = [propagate(v) for v in one]


def memory():
    # Previous end position is the next starting position. The
    # remembered flag gives the reversal at site zero exactly.
    v = [10*sum(w*timed_error(i,j) for j,w in row) for i,row in enumerate(rows)]
    assert Q(sum(v),8*8192)==Q(10,4)-Q(1925,4096)
    for e in (Q(0),Q(1,5),Q(1663,8192),Q(1,4)):
        # Evaluate a corrupted previous flag under stationary flow.
        err = sum(w*p*int(((i%4==0)^flip) != (i%4==0))
                  for i,row in enumerate(rows) for j,w in row
                  for flip,p in ((0,1-e),(1,e)))/(8*8192)
        assert err == e
        assert (10*err < Q(sum(v),8*8192)) == (e<Q(1663,8192))
    total = [0]*8
    scale = 1
    for n in range(1,10):
        total = [8192*x+y for x,y in zip(total,v)]
        scale *= 8192
        worst = min(a-10*scale*(i%4==0) for i,a in enumerate(total))
        if n>=8:
            assert (worst>0)==(n==9)
            print(n,'memory advantage',float(Q(worst,scale)))
        v = propagate(v)


if __name__ == '__main__':
    compare()
    memory()
