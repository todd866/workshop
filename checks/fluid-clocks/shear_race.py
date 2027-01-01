"""ShearRace finite checks. Standard Python 3.11+, no project imports."""
from cmath import exp, pi
from collections import Counter
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement, permutations
from math import gcd, factorial
from random import Random


def power(m, q):
    # Total squared multiplicity. Each class contributes ordered pairs.
    H = m**3
    bins = [0]*H
    a,b,c = q
    for i in range(m):
        for j in range(m):
            r = (i*a+j*b) % H
            for _ in range(m):
                bins[r] += 1
                r = (r+c) % H
    return sum(n*n for n in bins)


def hierarchical(m, q):
    return any(a == m*m and b % m == 0 and gcd(b//m,m) == gcd(c,m) == 1
               for a,b,c in permutations(q))


def population(m):
    # Unlabelled triples are expanded with their exact orbit sizes.
    H = m**3
    box = range(m*m+1)
    fit, wt, best = {}, {}, {}
    for q in combinations_with_replacement(box,3):
        P = power(m,q)
        assert (P == H) == hierarchical(m,q), (m,q,P)
        fit[q] = max(0, 2*H-P)
        wt[q] = 6
        for n in Counter(q).values():
            wt[q] //= factorial(n)
        for i in range(3):
            pair = q[:i]+q[i+1:]
            best[pair] = max(best.get(pair,0),fit[q])
    total = len(box)**3
    assert sum(wt.values()) == total
    opt = sum(wt[q] for q in fit if fit[q] == H)
    phi = sum(gcd(i,m)==1 for i in range(1,m+1))
    assert opt == 6*m*phi**2
    # A two-probe move can keep any one coordinate of a maximum.
    anchors = {x for q in fit if fit[q] == H for x in q}
    stuck = live = no_direct = no_better = 0
    one = {}
    for q in fit:
        for a in q:
            one[a] = max(one.get(a,0),fit[q])
    for q, value in fit.items():
        if value == H:
            continue
        if max(best[q[:i]+q[i+1:]] for i in range(3)) == value:
            stuck += wt[q]
            if value > 0:
                live += wt[q]
                if not anchors.intersection(q):
                    no_direct += wt[q]
                    if max(one[a] for a in q) == value:
                        no_better += wt[q]
    if phi == m-1:
        assert anchors == set(range(1,m*m+1)) and no_direct == 0
    if m==3:
        q=next(q for q in fit if 0 < fit[q] < H and
               max(best[q[:i]+q[i+1:]] for i in range(3)) == fit[q])
        r=next(r for r in fit if fit[r]==H and set(q).intersection(r))
        print("example",q,fit[q],H,r)
    print(f"{m:2} {total:8} {opt:6} {stuck:8} {live:8} {no_direct:8} {no_better:8}")
    return total,opt,stuck,live,no_direct,no_better


def actual_trace():
    # Evaluate the physical cyclic contraction directly on every triple of
    # 2-by-2 sign matrices. The scalar tests never compute a Fourier rank.
    m=2
    X=list(product((-1,1),repeat=4))
    def transform(A,a,b):
        return sum(A[i*2+j]*a**i*b.conjugate()**j for i,j in product(range(2),repeat=2))
    def tr(A,B,C):
        return sum(A[i*2+j]*B[j*2+k]*C[k*2+i] for i,j,k in product(range(2),repeat=3))
    for q in [(1,2,4),(1,3,4),(0,0,0),(.93,2.1,3.99)]:
        waves = [[exp(2j*pi*t*y/8) for y in q] for t in range(8)]
        data = [[(transform(A,u,v),transform(A,v,w),transform(A,w,u))
                 for u,v,w in waves] for A in X]
        energy = error = true = 0
        for a,b,c in product(range(16),repeat=3):
            ref = tr(X[a],X[b],X[c])
            out = sum(data[a][t][0]*data[b][t][1]*data[c][t][2] for t in range(8))/8
            true += ref**2
            energy += abs(out)**2
            error += abs(out-ref)**2
        assert true == 8*16**3
        assert abs(energy-error-true)<1e-6
        if isinstance(q[0],int):
            assert abs(energy/true-power(m,q)/8)<1e-10
        print("direct",q,round(energy/true,8),round(error/true,8))


def folds():
    # Compare all digit widths dividing N, for small targets. Phase scores
    # use residue counts for arbitrary integer probes on the full clock.
    trials=0
    for m in (2,3):
        N,H=m**4,m**3
        for d in range(1,N+1):
            if N%d:
                continue
            for q in combinations_with_replacement(range(m*m+1),3):
                bins=[1]+[0]*(H-1)
                for a in q:
                    bins=[sum(bins[(i-j*a)%H] for j in range(d)) for i in range(H)]
                assert sum(bins) == d**3
                P=Q(sum(x*x for x in bins),d**3)
                score=Q(d**3,H)*max(0,2-P)
                assert score <= 1 and (score == 1) == (d==m and hierarchical(m,q))
                if d==2*m and q==(1,m,m*m):
                    assert P==8 and Q(d**3,H)/P==1 and score==0
                trials+=1
    print(trials, "width/wiring competitors, including inverse-power ties")


def search(m, seed):
    # Use only measured power to rank candidates. The test for hierarchy is
    # applied after the search. Mutation is uniform, with no phase labels.
    r=Random(seed)
    W=m*m+1
    H=m**3
    phi=sum(gcd(j,m)==1 for j in range(1,m))
    p=Q(6*m*phi**2,W**3)
    limit=(12*p.denominator+p.numerator-1)//p.numerator
    for i in range(1,limit+1):
        q=tuple(r.randrange(W) for _ in range(3))
        if power(m,q)==H:
            assert hierarchical(m,q)
            return i, q
    raise AssertionError((m,seed,"no hit"))


if __name__ == '__main__':
    actual_trace()
    folds()
    print(" m    total   best    stuck     live   no_hit  no_gain")
    summary = [population(m) for m in range(2,9)]
    totals = [sum(row[i] for row in summary) for i in range(6)]
    assert totals == [473892,3084,4782,1368,36,0]
    print("totals", totals)
    for m in (3,4,6,8,10):
        print("blind search",m,search(m,2027))
