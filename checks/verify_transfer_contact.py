"""Enumerate one-party deviations by claim and check the contact threshold."""
from fractions import Fraction as Q
from verify_transfer_consent import table, distribution, kernels


def check():
    p,n = distribution(kernels(),(0,0),12,0,1,252)
    b = 36
    s,m,g,_,_ = table(p,n,b)
    c = Q(23,100)
    # Conditional gain from declining an offer against an always-offering partner.
    gain = {}
    for x,u in enumerate(p):
        if u:
            awards = sum(v*(int(x<=2*b)+int(x<=2*b-(y if y<=2*b else 0)))
                         for y,v in enumerate(p))
            gain[x] = int(x<=b)+c-Q(awards,2*n)
    surplus = g-c
    temptation = max(gain.values())
    assert sum(p[x]*gain[x] for x in gain) == -n*surplus < 0
    assert b in gain and gain[b] == temptation == c+m/2
    print("support",len(gain),"maximizers",[x for x in gain if gain[x]==temptation])
    print("surplus and temptation",float(surplus),float(temptation))
    for h,v,r in ((1,0,0),(1,0,Q(1,50)),(1,0,Q(1,20)),
                  (Q(99,100),0,Q(1,100)),(Q(99,100),Q(99,100),Q(1,100))):
        cut = temptation/((h-v)*surplus+(h-r)*temptation)
        print("keep, unused, reconnect",h,v,r,"cut",float(cut))
        for delta in (Q(95,100),Q(97,100),Q(99,100)):
            gap = surplus/(1-delta*(h-r))
            idle = (s+delta*r*gap)/(1-delta)
            linked = idle+gap
            assert linked == s+surplus+delta*(h*linked+(1-h)*idle)
            assert idle == s+delta*(r*linked+(1-r)*idle)
            slack = {x:delta*(h-v)*gap-gain[x] for x in gain}
            assert (min(slack.values())>=0) == (delta>=cut)
            if (h,v,r)==(1,0,0):
                print(delta,"minimum margin",float(min(slack.values())))
    S,T = surplus,temptation
    u = S/(2*(S+T))
    bonus = S*S/(4*(S+T))
    print("optimal support reliability",float(1-u),"minimum discount",float(T/(T+bonus)),
          "reconnect ceiling",float(bonus/T))
    assert Q(9996,10000)<T/(T+bonus)<Q(9997,10000)
    delta = Q(9998,10000)
    good = []
    for k in range(10001):
        a = Q(k,10000)
        h = 1-(1-a)**2
        test = delta*((h-a)*S+h*T)
        assert test == delta*(T+bonus-(S+T)*(1-a-u)**2)
        if test>=T:
            good.append(k)
    assert good == list(range(min(good),max(good)+1))
    print("grid in ten-thousandths",min(good),max(good))
    print("critical reconnection rate",float(surplus/temptation))


if __name__ == "__main__":
    check()
