"""Uniform constants for growing a signed population distinction."""
from fractions import Fraction as F
from verify_transfer_replacement import model, interior
from verify_transfer_masking import arrangement, moments

if __name__ == "__main__":
    a,b = [moments(arrangement(sign)) for sign in (1,-1)]
    assert a[:2] == b[:2] and b[2]-a[2] == F(3,8)
    for d in (F(1,1000), F(1,100)):
        left,right = interior(model(d,0,F(1,9)), F(1,10**6))
        lo,hi = left-F(1,100), right+F(1,100)
        assert 0 < lo < hi < 1
        assert min(x*(1-x) for x in (lo,hi)) > F(1,200)
        drift = d*F(1,200)*F(1,10**6)/3/2
        assert F(206,250)*drift > F(1,10**13)
        kick = d*left*(b[2]-a[2])/2/4
        assert 206*kick > F(1,10000)
        print(d, "tie interval", float(left), float(right),
              "growth increment >=",float(F(206,250)*drift),
              "initial score per batch fraction >=",float(206*kick))
