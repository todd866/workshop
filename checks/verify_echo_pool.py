"""Two inherited readers competing for the same replenishment."""
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction as Q
from verify_echo_inheritance import tables, MATCH, MISS, CODES


@lru_cache(None)
def moves(a,b,mode):
    out = defaultdict(int)
    def cost(code,ok,draw):
        write = code[0] if ok else code[1]
        switch = code[3] if write and draw else code[2]
        return int(write)+10*(int(not ok)+int(ok!=switch))
    for hit in (True,False):
        for other in ((True,False) if mode=='independent' else
                      (hit,) if mode=='same' else (not hit,)):
            for r in range(4):
                for s in range(4):
                    out[cost(a,hit,r),cost(b,other,s)] += 1
    return out


def pair(a,b,h,mode,pool=True,stop=False):
    # Each party gets 11 while both are solvent, then 22 for the survivor.
    dist = {(0,0):1}
    den = 1
    for _ in range(h):
        nxt = defaultdict(int)
        for (u,v),mass in dist.items():
            for (c,d),n in moves(a,b,mode).items():
                if stop and min(u,v)<0:
                    nxt[u,v] += mass*n
                    continue
                x = -1 if u<0 else max(-1,u+(11 if v>=0 or not pool else 22)-c)
                y = -1 if v<0 else max(-1,v+(11 if u>=0 or not pool else 22)-d)
                assert max(x,0)+max(y,0)<=max(u,0)+max(v,0)+22
                nxt[x,y] += mass*n
        den *= 64 if mode=='independent' else 32
        assert sum(nxt.values())==den
        dist=nxt
        yield tuple(Q(sum(max(0,t[i])*m for t,m in dist.items()),den) for i in (0,1))



def pay(a,b,mode='opposite',pool=True):
    return list(pair(a,b,4,mode,pool))[-1][0]


if __name__=='__main__':
    private = tables(10,1,Q(3,4),4)[-1]
    for k,n in zip(CODES,private):
        for opponent in (MATCH,MISS):
            assert pay(k,opponent,pool=False)==Q(n,8**4)
    assert [1024*pay(a,b) for a in (MATCH,MISS) for b in (MATCH,MISS)]==[
        17408,22974,17418,22939]
    for mode in ('opposite','same','independent'):
        a,m,v,d = [pay(i,j,mode) for i in (MATCH,MISS) for j in (MATCH,MISS)]
        x=(m-d)/(m-d+v-a)
        assert m>d and v>a
        resident=x*a+(1-x)*m
        assert resident==x*v+(1-x)*d
        print(mode,x,resident)
        if mode=='opposite':
            assert x==Q(7,9)
        for k in CODES:
            if k in (MATCH,MISS):
                continue
            for opponent in (MATCH,MISS):
                assert max(pay(k,opponent,mode),pay(k,opponent,mode,False))<17
    stop = [list(pair(a,b,4,'opposite',stop=True))[-1][0]
            for a in (MATCH,MISS) for b in (MATCH,MISS)]
    a,m,v,d = stop
    assert (m-d)/(m-d+v-a)==Q(9,29)
    assert stop==[Q(n,2048) for n in (34816,30515,34836,30506)]
    for k in CODES:
        if k not in (MATCH,MISS):
            for o in (MATCH,MISS):
                assert list(pair(k,o,4,'opposite',stop=True))[-1][0]<min(m,d)
    print('stop at closure',stop)
    for i in range(1,101):
        t=Q(i,100)
        for j in range(101):
            x=Q(j,100)
            left=x*17408+(1-x)*(17408+5566*t)
            right=x*17418+(1-x)*(17418+5521*t)
            assert left-right==45*t*(1-x)-10
    print('All 14 alternative codes checked against both residents.')
