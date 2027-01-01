"""Receipt calibration, selection bias and a conservative finite epoch."""
from fractions import Fraction as F
from math import factorial
from verify_transfer_convention import T, paths, flip, pairs, draw, transition, distance
from verify_transfer_payer import focal, intake, encounter


def local(j,path):
    signs = [0]
    for b in path:
        signs.append(signs[-1]^b)
    receipts = [int(signs[t] == signs[1])*(2-int(signs[t] == signs[j+1 if t>j else 0]))
                for t in (1,2,3)]
    assert 1+sum(receipts) == intake(0,j,path)[0]
    return F(15-60*(receipts[0]==2)-32*(receipts[1]==2),96)


def main():
    pay = focal(flip)
    scores = []
    for j in T:
        s = sum(F(3**(3-sum(a)),64)*local(j,a) for a in paths)
        assert s == pay[1]-pay[j]
        scores.append(s)
    assert scores == [F(5,32),0,F(-2,32)]
    for i in T:
        for j in T:
            assert intake(i,j,(0,0,0)) == [4,4]
            for a in paths:
                u,v = intake(i,j,a)
                if u == 4:
                    assert v <= 4 and encounter(i,j,a)[0] == 0
    price = F(189,2000)
    for q in (0,1):
        x = draw([F(1,3)]*3)
        for t in range(8):
            y,pool = transition(x,flip,q,1)
            correct = sum(a*b for a,b in zip(scores,pool))
            if t == 3:
                assert distance(x,y) <= F(61,100000)
                assert F(9249,100000) <= correct <= F(9250,100000) if not q else correct >= F(9648,100000)
            x = y
        # A random early endpoint sees held partners as well as new ones.
        partners = [y[0,0]*2,y[0,1],y[0,2]]
        naive = sum(a*b for a,b in zip(scores,partners))/sum(partners)
        print("policy, clean, all early",q,float(correct),float(naive))
        assert (correct > price) == bool(q)
        assert naive < price
    error = F(7,20)*(F(1,500)+F(1,6000))
    assert min(price-F(9250,100000), F(9648,100000)-price,
               F(9249,100000)+F(1,16)-price)-error >= F(12,10000)
    assert F(27,64)*F(12,10000) >= F(1,2000)
    assert 2*22000000*F(1,2000)**2 == 11
    assert sum(F(11**k,factorial(k)) for k in range(16)) > 24000
    for offset in (0,F(1,16)):
        values = {12000*(local(j,a)+offset-price) for j in T for a in paths} | {F(0)}
        assert all(v.denominator == 1 for v in values)
        assert max(values)-min(values) <= 12000
        assert max(map(abs,values))*22000000 < 2**38
    print("two signed 39-bit accumulators suffice for the scores")


if __name__ == "__main__":
    main()
