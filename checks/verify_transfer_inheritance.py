"""Enumerate local comparisons, funding, parent mixing and copying errors."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from verify_transfer_buffer import survive

words = list(product(range(2),repeat=3))


def fitness(w,e,cut):
    phases = list(product(range(2),repeat=3+cut))
    good = 0
    for x in phases:
        flow = tuple(x[i]^x[(i+1)%len(x)]^w[i] for i in range(3))
        for f in words:
            net = sum((2*s-1)*(s^r) for s,r in zip(flow,f))
            if net>0:
                good += e**sum(f)*(100-e)**(3-sum(f))
    return Q(good,len(phases)*100**3)


def children(p,mode,m):
    out = Counter()
    if mode=="whole":
        base = p
    elif mode=="pair":
        base = Counter()
        for a,b,mask in product(words,repeat=3):
            w = tuple((a,b)[mask[i]][i] for i in range(3))
            base[w] += p[a]*p[b]/8
    else:
        base = {w:Q(1,8) for w in words}
        for i in range(3):
            assert sum(p[w] for w in words if w[i])==Q(1,2)
    for w,f in product(words,repeat=2):
        v = tuple(x^y for x,y in zip(w,f))
        out[v] += base[w]*m**sum(f)*(1-m)**(3-sum(f))
    return out


def check():
    for e in (0,10,15,16,25):
        W = {w:fitness(w,e,False) for w in words}
        assert {fitness(w,e,True) for w in words}=={survive(1,e,3,1)}
        assert all(W[w]==survive(2-2*(sum(w)%2),e,3,1) for w in words)
        odd = W[(1,0,0)]
        even = W[(0,0,0)]
        s = (odd-even)/(odd+even)
        for mode,r in (("whole",1),("pair",Q(1,4)),("separate",0)):
            for m in (Q(0),Q(1,20),Q(1,2)):
                p = {w:Q(1,8) for w in words}
                z = Q(0)
                q = r*(1-2*m)**3
                for _ in range(6):
                    total = sum(p[w]*W[w] for w in words)
                    p = children({w:p[w]*W[w]/total for w in words},mode,m)
                    z = q*(z+s)/(1+s*z)
                    for w in words:
                        assert p[w]==(1+(2*(sum(w)%2)-1)*z)/8
                    assert abs(z)>=q*abs(s)
                if m==Q(1,20):
                    print(e,mode,float((1+z)/2))


if __name__ == "__main__":
    check()
