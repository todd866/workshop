"""Exact one-carrier fixation under proportional replacement after two contacts per round."""
from fractions import Fraction as Q
from math import lcm
from verify_transfer_choice import trial


def fixation(base, own, w, weights=None, *, settled=None):
    # Integer weights use one common scale for all compositions.
    scale = lcm(base.denominator, own.denominator, w.denominator)
    a,b,s = [int(z*scale) for z in (base,own,w)]
    num = den = 1
    for k in reversed(range(1,n)):
        carrier = n*a+b+(k-1)*s
        resident = n*a+k*s
        assert carrier > 0 and resident > 0
        assert k*carrier+(n-k)*resident == n*n*a+k*(b+(n-1)*s)
        assert carrier-resident == b-s
        if weights is not None:
            carrier, resident = weights(carrier, resident, n*scale)
        if settled is not None:
            carrier, resident = settled(carrier, resident, n*scale, k)
        # den/num is one plus the new ratio times the suffix normalizer.
        num,den = carrier*num,carrier*num+resident*den
    return num,den


n = 115
if __name__ == "__main__":
    p, v, w, margin = trial(n, 256)
    base = 2*(Q(10752,25)+margin)
    assert margin > 0
    for cost in (0, 1, (v-w)/p, Q(249,200)):
        own = v-p*cost
        num,den = fixation(base,own,w)
        assert (n*num > den) == (own > w)
        assert (n*num == den) == (own == w)
        assert 1000*abs(n*num-den) < den
        print("cost",float(cost),"fixation",num/den,"relative change", (n*num-den)/den)
    # Stress test: only the expected surplus over the free action earns entry
    # to a separate replacement pool. This is a different reproduction model.
    cost = 1
    own = v-p*cost
    base = 2*margin
    num,den = fixation(base,own,w)
    print("surplus only",num/den)
    assert n*num > 2*den
    print("570 mixed populations checked")
