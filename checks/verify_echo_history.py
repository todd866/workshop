"""History-independent certificate on the three symmetric prior components."""
from fractions import Fraction as Q
from itertools import product
from verify_echo_continuity import rows


def coefficients(prior, site, rule, complement):
    # For s = min(q,1-q), write each movement as a mixture of
    # leaving a bit unchanged and replacing it by a fair draw.
    # Return risk conditional on refreshing zero, one or two bits.
    costs = [0]*3
    for old in prior:
        for mask in range(4):
            for draw in range(4):
                loc = ((old & ~mask) | (draw & mask)) ^ complement
                for j,w in rows[loc]:
                    for hit in (0,1):
                        x = hit ^ (loc == site)
                        act = (rule >> (2*int(j%4 == 0)+x)) & 1
                        costs[mask.bit_count()] += w*(act != hit)
    return tuple(Q(v, len(prior)*4*8192*2*mult)
                 for v,mult in zip(costs,(1,2,1)))


def verify():
    for complement in (0,3):
        for prior in ((0,),(1,2),(3,)):
            site = (3 if prior == (0,) else 0) ^ complement
            # 1010 in binary copies the trace for either current flag.
            chosen = coefficients(prior,site,10,complement)
            assert chosen == (0,Q(1,4) if len(prior)==2 else 0,Q(1,4))
            for loc,rule in product(range(4),range(16)):
                test = coefficients(prior,loc,rule,complement)
                assert all(a<=b for a,b in zip(chosen,test))
    print('384 comparisons, each at all three refresh counts')


if __name__ == '__main__':
    verify()
    for q in (Q(0), Q(1,4), Q(1663,4096), Q(1,2), Q(2433,4096), Q(1)):
        s = min(q,1-q)
        risk = 2*(2*s)*(1-2*s)*Q(1,8)+(2*s)**2*Q(1,4)
        assert risk == s/2
        assert (risk>Q(1663,8192)) == (Q(1663,4096)<q<Q(2433,4096))
        print(q,risk)
