"""Exhaust the sixteen deterministic fading-mark codes. Integer settlement."""
from fractions import Fraction as Q
from itertools import product

CODES = list(product((False,True), repeat=4))
MATCH = (True,False,False,True)
MISS = (False,True,True,False)


def ledger(code, L, c, p, false=Q(0)):
    a,b,z,o = code
    net,need = Q(0),0
    for matched in (False,True):
        write = a if matched else b
        seen = p if write else false
        for change,prob in ((o,seen),(z,1-seen)):
            if not prob:
                continue
            misses = int(not matched) + int(change!=matched)
            cost = L*misses+c*write
            net += prob*(L-cost)/2
            need = max(need,cost-L-1)
    return net,need


def check():
    count = 0
    for L,c,q,t in product((2,5,10),(1,2,4),(Q(1,2),Q(3,4),Q(9,10)),range(1,21)):
        p = q**t
        scores = {k:ledger(k,L,c,p) for k in CODES}
        assert {k for k,(g,_) in scores.items() if g>0}==(
            {MATCH,MISS} if L*p>c else set())
        assert scores[MATCH]==((L*p-c)/2,c-1)
        assert scores[MISS]==((L*p-c)/2,L+c-1)
        if L*p>c:
            for balance in (c-1,L+c-2):
                assert [k for k,(g,r) in scores.items() if g>0 and r<=balance]==[MATCH]
        for k in (MATCH,MISS):
            value,need = ledger(k,L,c,p,Q(1,100))
            assert value==(L*(p-Q(1,100))-c)/2
            assert need==(max(c-1,L-1) if k==MATCH else L+c-1)
        count += len(scores)
    assert ledger(MATCH,10,1,Q(1))==(Q(9,2),0)
    assert ledger(MISS,10,1,Q(1))==(Q(9,2),0)
    print('codes checked',count)
    for t in (1,5,6):
        p = Q(3,4)**t
        print(t,ledger(MATCH,10,2,p),ledger(MISS,10,2,p))


if __name__ == '__main__':
    check()
