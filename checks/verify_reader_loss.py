"""Signed stationary response with independent clearing before each transfer."""
from collections import Counter
from fractions import Fraction as Q
from verify_resource_window import mul
from verify_shared_reader import P,T


def coefficients():
    counts = Counter((P[w],T[w]) for w in P)
    terms = []
    for (p,q),c in counts.items():
        term = [c*(q-p)]
        for x,y in counts:
            if (x,y)!=(p,q):
                term = mul(term,[1,x+y,x*y])
        terms.append(term)
    return [sum(row) for row in zip(*terms,strict=True)]


def contrast(L,w):
    p,q = P[w],T[w]
    return (q-p)*L/((1+(L-1)*p)*(1+(L-1)*q))


def mean(L):
    return sum(contrast(L,w) for w in P)/16


def region(cs,a,b):
    # x = (a + b*t)/(1+t) or a+t on the final interval
    out = [0]*len(cs)
    for j,c in enumerate(cs):
        term = [c]
        for _ in range(j):
            term = mul(term,[a,b if b is not None else 1])
        for _ in range(len(cs)-1-j):
            term = mul(term,[1,int(b is not None)])
        out = [x+y for x,y in zip(out,term,strict=True)]
    return [(v>0)-(v<0) for v in out]


if __name__ == '__main__':
    from verify_reader_duration import sign
    cs = coefficients()
    assert len(cs)==11 and cs[0]==0
    assert region(cs[1:],0,100) == [-1]*3+[1]*7
    assert region(cs[1:],100,10000) == [1]*6+[-1]*4
    assert region(cs[1:],10000,None) == [-1]*8+[1]*2
    assert mean(101)>0 and mean(10001)<0
    for left,direction in [(17277,1),(4167499,-1),(1297439658,1)]:
        assert direction*mean(Q(left,1000)) < 0 < direction*mean(Q(left+1,1000))
        print("mean length crossing between",left,"and",left+1,"thousandths")
    for L in (20,5000,1500000):
        assert sign(L)*mean(L)<0
        print("random duration mean contrast",float(mean(L)))
