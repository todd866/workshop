"""Rational enclosures for stationary phase-choice populations."""
from verify_echo_phase_choice import B, low, high, edge, S, Q, price

core = [9,10,21,85]


def edits(i):
    return [i^k for k in (1,2,4,8,16)]+[i%32+32*((i//32+k)%3) for k in (1,2)]


def check():
    for i in range(96):
        assert len(set(edits(i)))==7 and i not in edits(i)
        assert all(i in edits(j) for j in edits(i))
    assert [[j for j in edits(i) if j in core] for i in core]==[[],[],[85],[21]]
    assert [[j for j in edits(i) if 32<=j<64] for i in core]==[[41],[42],[53],[53]]
    M = 10**6
    tau = Q(1,10**9)
    W = Q(1,2000)
    lo,hi = Q(999,1000),Q(1001,1000)
    assert min(low+high)-price>=lo*B and max(low+high)<=hi*B<53*10**12
    assert all(max(low[i],high[i])+810*M<=B for i in range(32) if i not in (9,10,21))
    assert price==900*M
    assert tau*B/50 < M*Q(2,1000)
    assert 1857*M < S/2-edge-tau*B/50 < S/2-edge+tau*B/50 < 1859*M
    # Bound the normaliser and the map on the remaining coordinates.
    assert tau*B/50+max(1859*M*W,tau*7*hi*B*(1+W)*2) < M
    assert tau*7*hi*B*(1+W)/(809*M) < W
    # Bound the total sign-zero share rescaled by D/(tau B).
    assert Q(1857,901)*lo/(1+W)>Q(205,100)
    assert Q(1859,899)*hi<Q(208,100)
    assert Q(1857)*lo/((1+W)*(Q(1491,1000)*1859+2))>Q(66,100)
    assert Q(1859)*hi/(Q(1479,1000)*1857-2)<Q(69,100)
    assert Q(208,100)*7*W < Q(1,100)
    assert 2*hi*W < Q(101,100000)
    # Signs of the passive 21 balance at y=.51 and .52 and at a=.001.
    assert (1-Q(511,1000))*1857-900-1 > 5
    assert 900-(1-Q(518,1000))*1859-1 > 2
    assert (1-Q(6,1000))*1857-900-1 > 900
    assert tau*hi*B*(1+W)<Q(1,1000)*900*M
    for m in (Q(95,100),Q(97,100)):
        y = Q(52,100)
        b = 1-m
        lower = b*(lo*(m-y)-y*(Q(208,100)*b+Q(69,100)*m+Q(3,100)))-y*Q(101,100000)
        assert lower>0
        print("positive face",float(m),float(lower))
    for y,a,b,qmin in [(Q(5,1000),Q(1,1000),Q(994,1000),0),
                       (Q(51,100),Q(29,100),Q(2,10),Q(66,100)*Q(8,10))]:
        upper = hi*(a+W)+y*(Q(1,50)-Q(205,100)*b-qmin)
        assert upper<0
        print("negative face",float(y),float(upper))


if __name__=="__main__":
    check()
