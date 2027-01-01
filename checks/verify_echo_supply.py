"""Two competing writes. Symbolic boundary checks and finite stress cases."""
from fractions import Fraction as Q
from random import Random
from verify_defensive_echo import step
from verify_echo_retention import sample, weights


def boundary():
    lo,hi = Q(3,4),Q(4,5)
    for _ in range(80):
        t = (lo+hi)/2
        if 105*t*t*(4*t-3) < 2:
            lo = t
        else:
            hi = t
    assert 105*lo*lo*(4*lo-3) < 2 < 105*hi*hi*(4*hi-3)
    assert Q(90930304,10**8) < 1/(6*lo*(1-lo)) < 1/(6*hi*(1-hi)) < Q(90930305,10**8)
    f = step(Q(19,20),Q(4,5))
    assert f*Q(97,100) > Q(4,5) and f*Q(3,100) > Q(1,105)
    print('critical reliability', float(1/(6*lo*(1-lo))))


def shock():
    # Established phase bias and a newly recruited response share two scarce rounds.
    m,b = Q(7,8),Q(1,2)
    for _ in range(2):
        m = step(Q(9,10),m)/2
        b = 2*(1-m)*b*(6+3*b-4*b*b)/13
        print('one slot',float(m),float(b))
    assert b < Q(1,4)


def trial(rng,n,c,d):
    k = rng.binomialvariate(n,7/8)
    x = [n,0,0,0,0]
    for j in range(1700):
        requests = rng.binomialvariate(n,step(c,k/n)) if k else 0
        # Assign scarce slots independently, conditional on the request group.
        # Only requesters can compete, so sample their scarcity directly.
        both = rng.binomialvariate(requests,d)
        blocked = rng.binomialvariate(both,.5)
        k = requests - (both-blocked)
        if j == 1199:
            active = k/n
        if j >= 1200:
            w,total = weights(x,'vote')
            v = sample(rng,n-blocked,[3*total+50*a for a in w])
            u = sample(rng,blocked,[1]*5)
            x = [a+b for a,b in zip(u,v)]
    return active,(5*x[0]/n-1)/4,(1/x.count(max(x)) if x[0]==max(x) else 0)


if __name__ == '__main__':
    boundary()
    shock()
    rng = Random(11948)
    for n in (1000,100000):
        for c,d in ((.9,.06),(.95,0),(.95,.06),(.95,1)):
            rows = [trial(rng,n,c,d) for _ in range(100)]
            print(n,c,d,*(round(sum(col)/len(rows),6) for col in zip(*rows)))
