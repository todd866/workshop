"""Two-round timing comparison with one responsive family among fixed residents."""
from fractions import Fraction as Q
from math import comb
from itertools import product
from verify_transfer_retiming import terms


def trial(n, slots):
    # All scores and probabilities scaled to one common denominator.
    r = n-1
    den = 10000*10**r
    tab = [[x*den for x in terms(j)] for j in range(n)]
    assert all(x.denominator == 1 for row in tab for x in row)
    h,g = zip(*[(int(a),int(b)) for a,b in tab])
    spill = [0]+[j*(g[j-1]-g[j]) for j in range(1,n)]
    weights = [comb(r,j)*(slots-1)**(r-j) for j in range(n)]
    p = Q(sum(w*x for w,x in zip(weights,h)),den*slots**r)
    avg = Q(sum(w*x for w,x in zip(weights,g)),den*slots**r)
    own = others = unconditional = mass = 0
    for j in range(n):
        for k in range(n-j):
            w = comb(r,j)*comb(r-j,k)*(slots-2)**(r-j-k)
            own += w*h[j]*(g[k]-g[j])
            others += w*h[j]*(spill[j]-spill[k])
            unconditional += w*(g[k]-g[j])
            mass += w
    assert mass == slots**r and unconditional == 0
    # Redraw back to the same slot costs a move but changes no score.
    factor = (1-Q(1,3*n))*Q(slots-1,slots*mass*den**2)
    v, resident = own*factor, others*factor/r
    free_margin = (1-Q(1,3*n))*avg-Q(10752,25*3*n)
    assert v > 0 and (free_margin < 0) == (n == 116) and 2*free_margin+v > 0
    if n == 115:
        assert 0 < v-p*Q(249,200) < resident
    else:
        assert 2*free_margin+resident < 0
    for c in (0,v/p,v/p+1):
        policies = {(a,b): a*(v-p*c)+b*(-v-(1-p)*c)
                    for a,b in product((0,1),repeat=2)}
        assert max(policies.values()) == max(0,v-p*c)
    print(n, "alarm, gross, resident, baseline, break-even fees per redraw")
    print(*[float(x) for x in (p,v,resident,free_margin,v/p,(v-resident)/p,
                               (v+2*free_margin)/p)])
    assert 0 < resident < v and 2*free_margin+v-p > 0 and v-p > resident
    return p, v, resident, free_margin


if __name__ == "__main__":
    trial(115,256)
    trial(116,256)
