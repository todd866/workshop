"""Selection from settled balances, with mutation of a single table entry."""
from collections import defaultdict
from fractions import Fraction as Q

from verify_echo_receipt import CODES, MATCH, MISS, ledger


def events(code,L,c,p):
    a,b,z,o = code
    out = defaultdict(int)
    for hit in (False,True):
        write = a if hit else b
        seen = p.numerator if write else 0
        for change,count in ((o,seen),(z,p.denominator-seen)):
            if count:
                delta = L+1-L*(int(not hit)+int(change!=hit))-c*write
                out[delta] += count
    assert sum(out.values()) == 2*p.denominator
    assert Q(sum(x*n for x,n in out.items()),2*p.denominator)==1+ledger(code,L,c,p)[0]
    return out


def payouts(code,L,c,p,h):
    dist = {0:1}
    moves = events(code,L,c,p)
    for _ in range(h):
        nxt = defaultdict(int)
        for b,m in dist.items():
            for x,n in moves.items():
                if b+x>=0:
                    nxt[b+x] += m*n
        dist = nxt
        yield sum(b*m for b,m in dist.items())


def tables(L,c,p,h):
    return list(zip(*(payouts(k,L,c,p,h) for k in CODES)))


def population(row,den,steps):
    # With probability 1/den flip one uniformly chosen table entry.
    counts = [1]+[0]*15
    for _ in range(steps):
        out = [x*y for x,y in zip(row,counts)]
        counts = [4*(den-1)*out[i]+sum(out[i^(1<<b)] for b in range(4))
                  for i in range(16)]
    return [Q(x,sum(counts)) for x in counts]


if __name__=='__main__':
    assert CODES[9]==MATCH and CODES[6]==MISS
    rows=tables(10,1,Q(3,4),20)
    for h,row in enumerate(rows,1):
        assert row[9]*4==17*h*8**h
        assert row[0]==row[1]==h*8**h
        winners=[i for i,x in enumerate(row) if x==max(row)]
        assert winners==([2,3,6,7] if h==1 else [6] if h<=4 else [9])
        if h in (2,4,5,10):
            for den in (100,10):
                freq=population(row,den,100)
                assert freq[winners[0]]>Q(1,2)
                assert all(x>0 for x in freq)
                print(h,den,*[round(float(freq[i]),6) for i in (9,6)])
    # Full credit control. No stopping, signed final balances.
    assert ledger(MATCH,10,1,Q(3,4))[0]==ledger(MISS,10,1,Q(3,4))[0]==Q(13,4)
    for L in (4,6,8,10,12):
        for p in (Q(1,2),Q(3,4),Q(9,10)):
            hist=tables(L,1,p,32)
            first=next(i for i,r in enumerate(hist,1) if r[9]>r[6])
            assert 4<=first<=6 and all(r[9]>r[6] for r in hist[first-1:])
            print(L,p,first)
