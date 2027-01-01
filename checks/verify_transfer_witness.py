"""Exact trial bounds and a control that omits observation of contact."""
from fractions import Fraction as F
from itertools import product
from math import comb
from verify_transfer_convention import T, pairs, paths, flip, draw, transition
from verify_transfer_payer import intake, encounter


def lower_tail(n,k,p):
    return sum(comb(n,i)*p**i*(1-p)**(n-i) for i in range(k))


if __name__ == "__main__":
    for i,j in product(T,repeat=2):
        marker = F(0)
        for path in paths:
            a,b = intake(i,j,path)
            if a == 4:
                assert b <= 4 and encounter(i,j,path)[0] == 0
                marker += 3**(3-sum(path))*F(1,64)
            if a == 3 and b > 4:
                assert b == 5
        assert marker >= F(27,64)
    weights = [sum(3**(3-sum(path)) for path in paths
                   if intake(0,j,path) == [3,5]) for j in T]
    assert weights == [0,3,12]
    for q in (0,1):
        x = draw([F(1,3)]*3)
        for _ in range(4):
            x,pool = transition(x,flip,q,1)
        e,m,l = pool
        assert m+4*l > F(69,100)
        # Observe only a receipt of three after a marker. This includes
        # pairs that both earned three and could not pay to stay.
        blind = sum(pool[j]*F(3**(3-sum(path)),64)
                    for j,path in product(T,paths) if intake(0,j,path)[0] == 3)
        real = q*(3*m+12*l)/64
        print("policy, after marker: receipt only, confirmed",q,float(blind),float(real))
        assert blind > F(1,10)
    floor = F(69,100)-F(4*8,5)*(F(1,500)+F(1,6000))
    stray = F(12,64)*F(8,5)*F(1,12000)
    noise = F(1,40000)
    assert floor >= F(67,100) and stray+noise <= F(1,20000)
    assert F(27,64)*(F(3,64)*floor-stray)-noise >= F(13,1000)
    n = 1152
    false_narrow = lower_tail(n,3,F(13,1000))
    false_broad = comb(n,3)*F(1,20000)**3
    assert max(false_narrow,false_broad) < F(1,12000)
    print("miss, false alarm upper bounds",float(false_narrow),float(false_broad))
    # With the same count and independent false marks at 0.1%,
    # even a perfectly narrow population fails the target.
    spurious = 1-lower_tail(n,3,F(1,1000))
    print("0.1% independent false marks",float(spurious))
    assert spurious > F(1,10)
