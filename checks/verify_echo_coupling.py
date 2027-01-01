"""Replace a share of encounters by independent movements at fixed marginals."""
from verify_echo_quorum import Q, base, score, mu, target, exp_lower
from verify_echo_contacts import payoff, price
from verify_echo_tariff import masks

passive = (5,6)
slope = payoff(5,1)-payoff(5,0)
independent = Q(5,16)
limit = Q(51,100)


def check_masks():
    original = [[Q(n,16) for n in law] for law in masks]
    mixed = [(1-independent)*a+independent*b for a,b in zip(*original)]
    assert mixed == [Q(n,256) for n in (121,55,55,25)]
    for law in original+[mixed]:
        assert sum(law)==1 and law[1]+law[3]==law[2]+law[3]==independent
    assert slope==Q(8869514175,2)
    # Even after complete scrambling, a nonpayer can profit from sensing.
    for x in (independent,Q(1)):
        assert score(5,x)==score(6,x)
        assert all(score(5,x)>score(j,x) for j in range(16) if j not in passive)
    for i in passive:
        for wide in (0,1):
            assert payoff(i,wide)==payoff(5,wide)
            assert score(i+16,0)==payoff(i,1)-price
    for i in range(32):
        neighbors = [i^(1<<b) for b in range(5)]
        hits = sum(j in target for j in neighbors)
        if i in passive:
            assert hits==1
        elif i in target:
            assert sum(j in passive for j in neighbors)==1 and hits==0
        else:
            assert hits<=2


if __name__ == "__main__":
    check_masks()
    # Affine interpolation keeps every fitness inside this range.
    weights = [base+score(i,x) for i in range(32) for x in (0,1)]
    weights += [base+payoff(i,0)-price for i in range(16)]
    assert min(weights)/max(weights)>Q(999,1000)
    assert max(weights)>17*10**12
    gap = slope*limit*Q(2,5)-price
    assert 0<gap<4700000
    assert Q(4700000,4*17*10**12)<Q(70,10**9)
    assert mu/5*(Q(1,5)-Q(1,1000))==Q(398,10**9)
    t = Q(4,10**7)
    assert (Q(2,5)+Q(320,10**9))*t*Q(5,6)<Q(140,10**9)
    power = t*35000000*(6000000*Q(180,10**9)-Q(2,5))
    assert exp_lower(power)>10000
    print("advantage at 60%",float(gap),"six million survival upper",float(1/exp_lower(power)))
