"""Consent, mismatch thresholds and exact 64-state signalling games."""
from verify_reader_consult import Q, game, p, t, partner, rate

G = (t[1]-p[1])*partner/4
S,L = rate*Q(1,10**8),Q(4,10**13)
fee = Q(1,10)
# Any reader contrast lies in [-1,1]. The candidate stays unchanged.
assert Q(1,2)-abs(partner)/4 > fee
assert G > 0
silent,cue,active = (0,12),(0,14),(2,14)


def check(m,j,expected,stable):
    masses = (1-2*m+j,m-j,m-j,j)
    assert min(masses) >= 0 and sum(masses) == 1
    # Enumerate private consent at all four visible type pairs.
    # The general comparison for hidden qualities is in ReaderBarter.
    x,y = Q(1,2),Q(1,2)+G
    own = other = cost = Q(0)
    for w,(u,v) in zip(masses,[(0,0),(0,1),(1,0),(1,1)]):
        trade = v*y-fee > (1-u)*x and u*x-fee > (1-v)*y
        assert trade == (u == v == 1)
        if trade:
            other += w
            cost += w*fee
        else:
            own += w*(1-u)
    assert (own,other,cost) == (1-m,j,j*fee)
    # The common positive normalisation preserves every strict comparison.
    total = own+other
    print('m,j',m,j)
    assert game(Q(1,2),other/total,Q(1,10**8)/total,Q(4,10**13)/total) == (expected,stable)


if __name__ == '__main__':
    threshold = 2*S/G
    upper = 1-2*L/G
    stay = 1-L/G
    assert Q(378,1000)**2 < threshold < Q(379,1000)**2
    assert Q(486,1000) < upper < Q(487,1000)
    assert Q(743,1000) < stay < Q(744,1000)
    print(float(threshold),float(upper),float(stay))
    for m,end,stable in [(Q(3,10),cue,[cue]),(Q(2,5),active,[active]),
                         (Q(3,5),silent,[silent,active]),(Q(4,5),silent,[silent])]:
        check(m,m*m,[end],stable)
    check(Q(2,5),Q(0),[cue],[cue])
    check(Q(3,10),Q(3,10),[active],[active])
