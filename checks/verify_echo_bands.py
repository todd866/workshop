"""Exact envelopes for three stages of the finite contact game."""
from verify_echo_quorum import Q, exp_lower, fitness, target, base, score, mu
from pathlib import Path
import re

P = base+score(21,0)
N = 35_000_000
million = 10**6


def envelope(r):
    # For each affine passive payoff check the quadratic gap at its
    # endpoints and at any interior minimum, on both sides of r.
    def gap(i,x):
        return (1-x)*(P-base-score(i,x))+3600*million*max(0,x-r)
    for i in range(16):
        a = score(i,1)-score(i,0)
        for lo,hi in [(Q(0),r),(r,Q(1))]:
            yield gap(i,lo)
            yield gap(i,hi)
            b = base+score(i,0)-P-a+(3600*million if lo==r else 0)
            if a>0 and lo < -b/(2*a) < hi:
                yield gap(i,-b/(2*a))


def early():
    src = Path(__file__).resolve().parents[1]/"lean/mathlib/Unification/Signalling/EchoQuorum.lean"
    rows = re.findall(r"^  \((\d+), (\d+)\)",src.read_text(),re.M)
    assert len(rows)==32
    v = [Q(int(w),10**19) for _,w in rows]
    g = [x-x*x/2 for x in v]
    for i,(f,_) in enumerate(rows):
        assert int(f)==4*fitness[i] and 0<=v[i]<=Q(150,million)
        future = (1-mu)*g[i]+mu/5*sum(g[i^(1<<k)] for k in range(5))
        assert fitness[i]*future/(P-2000*million) >= Q(200001,200000)*v[i]+Q(5,10**15)


if __name__ == "__main__":
    early()
    assert all(P-base-score(i,0)>=3600*million for i in range(16,32) if i not in target)
    for r,d in [(10,2000),(61,320),(64,250)]:
        low = min(envelope(Q(r,100)))
        assert low >= d*million
        print("through",r,"percent, gap",float(low/million))
    assert (1-mu)*P/(P-320*million)*(1-Q(4,million)) >= Q(1250005,1250000)
    assert (1-mu)*P/(P-250*million) >= Q(10000042,10000000)
    t = Q(209,10**7)
    a = 1-t/2
    assert Q(10000042,10000000)*(a+Q(3,10)*t*a*a)>1
    assert min(fitness)*(1-mu)/max(base+score(i,x) for i in range(32) for x in (0,1)) > Q(9993,10000)
    assert Q(64,100)*Q(9993,10000)*a > Q(6395,10000)
    assert 14*200000+65*million+5*250000 < 70*million
    powers = [65*million*Q(5,10**15)-Q(150,16384*million),
              Q(8,million)*(Q(1,10)-Q(1,32)), t/100, t*Q(395,10000)]
    failure = [k/exp_lower(N*x) for k,x in zip([1,1,1,10**9],powers)]
    print("failure",list(map(float,failure)),float(sum(failure)))
    assert sum(failure)<Q(1,1000)
