"""Exact release-count likelihoods after the audited transactions."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import comb
from verify_transfer_pivotal import audit, many, improve
from verify_transfer_age import score

rows = []
assert improve(many,115,capture=rows)==(533,188442,2335,115)
groups = defaultdict(list)
audit(rows,lambda i,j,d: groups[i,j].append(d))
offers = [d for g in groups.values() for d in g]
assert len(offers)==400
N = 115*1653
# Charge one slot for each participant in every overloaded episode.
loads = Counter(len({i for i,r in enumerate(rows) if a in r and b in r})
                for a in range(116) for b in range(a))
assert sum(r*n for r,n in loads.items()) == N
base = sum(r*n for r,n in loads.items() if r>29)
print("capacity and baseline",N,base,"range",min(offers),max(offers),flush=True)


def releases(n):
    # Coefficients of (15+z)^j (8+8z)^(n-j), denominator 16^n.
    return [[sum(comb(j,a)*15**(j-a)*comb(n-j,k-a)*8**(n-j)
                 for a in range(max(0,k-n+j),min(j,k)+1))
             for k in range(n+1)] for j in range(n+1)]


for n in (1,4,16,32,64,128):
    dist = releases(n)
    assert all(sum(d)==16**n for d in dist)
    # Slot indices base-n through base-1 (zero based).
    ordered = {d:dist[max(0,min(n,n+d))] for d in set(offers)}
    for mode in ("ordered","random"):
        den = 16**n
        if mode=="ordered":
            laws = ordered
        else:
            den *= comb(N,n)
            laws = {}
            for d in set(offers):
                fresh = base+d
                weights = [comb(fresh,j)*comb(N-fresh,n-j) for j in range(n+1)]
                assert sum(weights)==comb(N,n)
                laws[d] = [sum(w*x for w,x in zip(weights,col)) for col in zip(*dist)]
        assert all(sum(d)==den for d in laws.values())
        # Matched pair with the same two private changes.
        pair = Q(sum(map(max,laws[-88],laws[115])),2*den)
        if mode == 'random':
            assert pair <= Q(1,2)+Q(n*203*7,32*N)
        if mode=="ordered" and n<=88:
            assert pair == score(n,1,8,16)[0]
        # Full pooling. The best count reader earns the positive conditional
        # savings. A reference reader knows the two private changes but cannot see the count.
        gain = 0
        for group in groups.values():
            net = [sum(-2*d*laws[d][k] for d in group) for k in range(n+1)]
            gain += sum(max(0,x) for x in net)-max(0,sum(net))
        uplift = Q(gain,115*400*den)
        assert 0 <= uplift <= Q(2353,11500)
        spent = Q(sum(k*laws[d][k] for k in range(n+1) for d in offers),400*den)
        print(n,mode,"accuracy, mean gain, releases, break-even price",
              *(round(float(x),8) for x in (pair,uplift,spent,uplift/spent)),flush=True)
