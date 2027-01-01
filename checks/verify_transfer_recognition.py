"""Pay for recognition before a pair of probes. Compare every binary policy."""
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
from verify_transfer_provision import availability


def check():
    outcomes = {}
    for same in (False,True):
        ids = (0,0) if same else (0,1)
        outcomes[same,False] = availability(ids)
        outcomes[same,True] = Q(7,8)*availability(ids+(max(ids)+1,))
    cases = 0
    for t,f,r,h in ((1,0,Q(1,100),0),(Q(1,2),0,0,Q(1,20)),
                    (Q(1,2),Q(1,100),0,Q(1,20)),(Q(1,2),0,0,Q(3,35)),
                    (Q(1,2),Q(1,2),0,0),(1,0,0,0)):
        def decision(k):
            def paid(yes,no):
                return (1-r)*sum(count*(p*(1-h)*outcomes[same,yes]+(1-p)*outcomes[same,no])
                                 for same,count,p in ((True,1,t),(False,k-1,f)))
            free = max(outcomes[True,b]+(k-1)*outcomes[False,b] for b in (False,True))
            best = max(paid(y,n) for y,n in product((True,False),repeat=2))
            margin = (1-r)*t*(36-420*h)-384*r-(k-1)*((1-r)*f*(39+441*h)+480*r)
            assert 512*(paid(True,False)-free)==margin
            assert (best>free)==(margin>0)
            return Q(t+(k-1)*f,k) if best>free else Q(0)
        prob = {k:decision(k) for k in range(2,101)}
        cases += len(prob)
        dist = {2:Q(1)}
        for _ in range(98):
            nxt = defaultdict(Q)
            for k,w in dist.items():
                nxt[k+1] += w*prob[k]
                nxt[k] += w*(1-prob[k])
            dist = {k:w for k,w in nxt.items() if w}
        assert sum(dist.values())==1
        print(t,f,r,h,"first stop",next((k for k,v in prob.items() if not v),None),
              "mean",float(sum(k*w for k,w in dist.items())))
    print(cases,"comparisons")


if __name__ == "__main__":
    check()
