"""Strictly improving edits after a shared orientation has been established."""
from functools import lru_cache
from verify_switching_reader import P,T,all_masks,den,Q,optimum

ps,qs = all_masks(P),all_masks(T)


def landscape(h,target):
    side = 1 if qs[target]>ps[target] else -1

    @lru_cache(None)
    def data(m):
        p,q = Q(ps[m],den),Q(qs[m],den)
        a = (1-2*h)*(1-p)*(1-q)
        c = p*q+h*(p*(1-q)+q*(1-p))
        return side*(q-p),a,1-a-c,c

    @lru_cache(None)
    def score(m):
        return optimum(Q(ps[m],den),Q(qs[m],den),h)[:2]

    def improves(m,z,joint):
        u,a,b,c = data(m)
        v,d,e,f = data(z)
        if v<=0:
            return False
        if joint:
            lo,hi = score(m)
            l,r = score(z)
            if l>hi:
                return True
            assert r<lo or r==lo==hi==l
            return False
        if a<=c:
            return v>u
        # Test X + Y sqrt(a/c) > 0 at the resident optimum.
        X = v*(2*a)-u*(d+f*a/c)
        Y = v*b-u*e
        if X>=0 and Y>=0:
            return X+Y>0
        if X<=0 and Y<=0:
            return False
        return X*X*c>Y*Y*a if X>0 else Y*Y*a>X*X*c

    return data,score,improves


def terminal(improves,joint):
    @lru_cache(None)
    def ends(m):
        options = [m^(1<<i) for i in range(16) if improves(m,m^(1<<i),joint)]
        return set().union(*(ends(z) for z in options)) if options else {m}
    return ends


def trial(h,target,expected):
    data,score,improves = landscape(h,target)
    seeds = [1<<i for i in range(16) if data(1<<i)[0]>0]
    assert len(seeds)==8
    if h == Q(1,100):
        m = 1<<15
        assert score(m)[0] > max(score(s)[1] for s in seeds if s!=m)
        # Equivalent probability pairs share a response at every length.
        representatives = {(x,y):i for i,(x,y) in enumerate(zip(ps,qs,strict=True))}
        assert sum((x,y)==(ps[m],qs[m]) for x,y in zip(ps,qs,strict=True)) == 1
        assert not any(improves(m,z,False) for z in representatives.values())
        assert score(target)[0] > 4*score(m)[1]
        for s in seeds:
            if s == m:
                continue
            u,a,b,c = data(m+s)
            def beats(L):
                gain = u*L/(a+b*L+c*L*L)
                assert gain<score(m)[0] or gain>score(m)[1]
                return gain>score(m)[1]
            hi = 21000
            if not improves(m,m+s,True):
                assert s == 1
                continue
            assert beats(700) and not beats(hi)
            lo = 700
            while hi-lo>1:
                mid = (hi+lo)//2
                if beats(mid):
                    lo = mid
                else:
                    hi = mid
            assert lo == (9166 if s in (32,1024) else 10102)
            assert c*hi*hi > a and 2*hi < 20911
        assert optimum(Q(ps[m],den),Q(qs[m],den),h)[2]==Q(20911233,1000)
    for joint in (False,True):
        ends = terminal(improves,joint)
        possible = sum(target in ends(s) for s in seeds)
        forced = sum(ends(s)=={target} for s in seeds)
        assert possible == forced == (8 if joint else expected)
        print(h,target,joint,forced)


if __name__ == '__main__':
    for h,target,count in [(Q(1,10000),26752,8),(Q(1,1000),26752,8),
                           (Q(1,100),38504,6),(Q(1,4),38504,7),
                           (Q(49,100),27030,4),(Q(49,100),38505,1)]:
        trial(h,target,count)
