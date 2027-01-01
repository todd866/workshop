"""Exact finite-reserve control for the balanced exchange. No data files."""
from fractions import Fraction as Q
from itertools import product


def transitions(b, cap, L, fee, error):
    # Net increment before clipping and probability.
    for name, changes in (
        ('fixed', [(1,Q(1))]),
        ('alternate', [(L+1,Q(1,2)),(1-L,Q(1,2))]),
        ('read', [(L+1-fee,(1-error)/2),(1-fee,Q(1,2)),(1-L-fee,error/2)])):
        yield name, [(min(cap,b+x),p) for x,p in changes if p]


def check(L, fee, error, horizon):
    T = L+fee-1
    d = fee-1+error*T
    policy = []
    for b in range(T+1):
        options = {}
        for name, branches in transitions(b,T,L,fee,error):
            assert sum(p for _,p in branches)==1
            safe = min(t for t,_ in branches)>=0
            if name=='read':
                assert safe==(b==T)
            if safe:
                change = sum(p*(t-b) for t,p in branches)
                assert 2*change <= (-d if name=='read' else 2)
                options[name] = branches
        policy.append(options)
    # Solve every safe finite-horizon decision, also compare the full-only rule.
    best = simple = [Q(0)]*(T+1)
    for n in range(1,horizon+1):
        def value(old,name,branches):
            return (name=='read')+sum(p*old[t] for t,p in branches)
        best = [max(value(best,k,v) for k,v in opts.items()) for opts in policy]
        simple = [value(simple,move,opts[move]) for b,opts in enumerate(policy)
                  for move in ['read' if b==T else 'fixed']]
        for b in range(T+1):
            assert (2+d)*best[b]<=2*(n+b)
            assert (2+d)*simple[b]>=2*(n+b-T)
            assert simple[b]<=best[b]
    # Independent stationary check by weighting visits in a refill cycle.
    mass = [error/2 + (Q(1,2) if b>=T+1-fee else 0) for b in range(T)]+[Q(1)]
    assert sum(mass)==1+d/2
    flow = [Q(0)]*(T+1)
    for b,opts in enumerate(policy):
        for t,p in opts['read' if b==T else 'fixed']:
            flow[t] += mass[b]*p
    assert flow==mass
    return 1/sum(mass)


if __name__ == '__main__':
    for L,fee,e in product((2,4,10), (1,2,3), (Q(1,10),Q(1,4),Q(1,2))):
        check(L,fee,e,20)
    rate = check(10,2,Q(1,10),100)
    assert rate==Q(20,41)
    print('27 parameter triples. Example read fraction',rate,'mean surplus',1+2*rate)
    alive = {11:Q(1)}
    for _ in range(100):
        following = {}
        for b,mass in alive.items():
            for t,p in dict(transitions(b,11,10,2,Q(1,10)))['read']:
                if t>=0:
                    following[t] = following.get(t,Q(0))+mass*p
        alive = following
    survival = sum(alive.values())
    assert Q(19,20)**100 < survival <= (1-Q(1,400))**50
    print('Always-read survival at 100 rounds',float(survival))
