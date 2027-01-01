"""Boundary invasion during continuous replacement via neutral renewal rates."""
from fractions import Fraction as F
from verify_transfer_spillover import response, bounds, gap, crossing
from verify_transfer_prevalence import lifetime, types, contraction, variation


def model(death,newborn,fee):
    action = response(fee)
    A = {(t,b):lifetime(t,b,action,death,newborn) for t in types for b in types}
    fast = {key:{s:list(map(float,row)) for s,row in a.items()} for key,a in A.items()}
    L = contraction(A)
    assert L < F(1,2)
    vd = variation(lambda t,b,i,j:A[t,b][i,j][3])
    centered = variation(lambda t,b,i,j:A[t,b][i,j][4]-2*A[t,b][i,j][3])
    return A,fast,L,centered,vd


def classify(params):
    out = []
    for q in (F(0),F(1)):
        a,b = gap(q,*params)
        assert a > 0 or b < 0
        out.append(1 if a > 0 else -1)
    return tuple(out)


def interior(params, minimum=0):
    n = 2048
    for i in range(n):
        (_,_,a,e),(_,_,b,f) = bounds(F(2*i+1,2*n),F(1,2*n),*params)
        assert a-b-e-f > minimum
    return crossing(params)[2:]


if __name__ == "__main__":
    expected = {(0,F(1,9)):"ABBBC", (0,F(14,125)):"BBBCC",
                (2,F(1,9)):"ABBCC", (2,F(14,125)):"BBCCC"}
    outcomes = {(1,1):"A",(-1,1):"B",(-1,-1):"C"}
    for newborn in (0,2):
        for fee in (F(1,9),F(14,125)):
            for m,label in zip((1,10,50,100,200),expected[newborn,fee]):
                params = model(F(m,10000),newborn,fee)
                assert outcomes[classify(params)] == label
                print(newborn,fee,m,label)
                if newborn == 0 and fee == F(1,9) and m in (10,100):
                    left,right = interior(params)
                    a,b = (183,186) if m == 10 else (8646,8649)
                    assert F(a,10000) < left < right < F(b,10000)
                    print("interior",float(left),float(right))
