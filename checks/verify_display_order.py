"""Enumerate all 4-cue truth tables by direct bit flips, without Fourier coefficients."""
from fractions import Fraction as F

# Each tuple gives the two per-cue error rates and the price per unit influence.
cases=[(F(1,d),F(2,d),p) for d in (5,10,20,40) for p in (F(0),F(1,20))]
def score(e,f,c,k):
    return (1-2*e)**k-(1-2*f)**k-c*k

def test(e,f,c,shared):
    def mass(r,m):
        if shared:
            return (1-r if m==0 else r if m==15 else 0)
        return r**m.bit_count()*(1-r)**(4-m.bit_count())
    # Difference in correlations equals twice the difference in disagreement.
    return [2*(mass(f,m)-mass(e,m))-c*(m.bit_count()==1) for m in range(16)]

def direct():
    # For each mask m compare f(x) with f(x XOR m) on all sixteen contexts.
    tables=[]
    for word in range(1<<16):
        values=[(word>>i)&1 for i in range(16)]
        ds=[sum(v!=values[i^m] for i,v in enumerate(values)) for m in range(16)]
        tables.append((word,ds))
    return tables

if __name__=='__main__':
    tables=direct()
    for e,f,c in cases:
        for shared in (False,True):
            weights=test(e,f,c,shared)
            den=40**4
            assert all((w*den).denominator==1 for w in weights)
            co=[int(w*den) for w in weights]
            vals=[sum(i*j for i,j in zip(ds,co)) for _,ds in tables]
            maxval=F(max(vals),16*den)
            expected=max(score(e,f,c,k) for k in range(2 if shared else 5))
            assert maxval==expected
            assert all(vals[w]==vals[65535-w] for w in range(65536))
        options=[score(e,f,c,k) for k in range(65)]
        k=max(range(65),key=options.__getitem__)
        print(e,f,c,'first maximiser to 64',k,'net',float(options[k]))
