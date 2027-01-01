"""Exact rational bounds for CLOCK_RAY_WRITE. No external dependencies."""
from fractions import Fraction as F
from math import isqrt


def root(q, up=0):
    den = 10**15
    n = isqrt(q.numerator*den**2//q.denominator)
    assert F(n,den)**2 <= q < F(n+1,den)**2
    return F(n+up,den)


A,B,S = F(21,121), F(11,36), F(56,81)
I = A+B
c, eps = F(1,50), F(1,10**18)
U,V = 1-c/A, 1-c/B
dU, error, width = F(1,10**10), F(1,10**5), F(12,1000)
wa, wb, ws = F(551,110), F(151,30), F(241,45)

# A zero of the required orientation once per period. The nearest B phase
# is within half the gap after a single circuit of the relative phase.
ratio = (wb-eps**2/4)/(wa-eps**2/4)
assert F(10024,10000)**2 < wb/wa <= ratio < F(10025,10000)**2
assert 418*F(24,10000) > 1
assert 420*2*F(22,7)/F(223,100) < 1200
assert 1230*eps < dU
half = F(18,1000)
angle = F(22,7)*F(25,10000)
assert angle + half*F(225,100) < F(49,1000)
assert F(736,1000)*angle/F(223,100) < F(27,10000)
assert half*F(17,100) > F(27,10000) and half*F(56,100) < width
assert root(2*(U-dU)*B)*(1-F(49,1000)**2/2)-10*eps > F(73,100)
assert root(2*(U+dU)*A,1)+10*eps < F(56,100)
assert root(2*(U+dU)*B,1)+10*eps < F(736,1000)

# The velocity box at an arbitrary admitted contact (not just our witness).
def speeds(weight,omega2):
    return (root(2*weight*(U-dU)-omega2*width**2),
            root(2*weight*(U+dU),1))


p0,p1 = speeds(A,wa)
q0,q1 = speeds(B,wb)
a0,a1 = (root(S,j)*F(99,49) for j in (0,1))
b0,b1 = (root(S,j)*F(54,29) for j in (0,1))
assert b0*q0 > a1*p1 and a0 > b1
extra = ws*(a1-b0)**2*width**2
H = (S/8*(a0*p0+b0*q0)**2, S/8*((a1*p1+b1*q1)**2+extra))
L = (S/8*(b0*q0-a1*p1)**2, S/8*((b1*q1-a0*p0)**2+extra))
print('per-mouth work H, L',*[tuple(map(float,row)) for row in (H,L)])
assert F(3693,10000) < H[0] < H[1] < F(3702,10000)
assert F(365,100000) < L[0] < L[1] < F(38,10000)

# Uniform absolute errors. Each spectral sine/cosine coefficient has
# bounded variation and zero boundary values. See the derivation.
tv = 10**6
assert 4*F(1,2)*2*4*6*F(1,3)*4*77*6*7 < tv
assert 4*tv*eps*1000 < F(1,10**6)
# Sharper split at tv/4, using |tail speed| <= 4 and <= tv/t.
tail = eps*(16*F(tv,4)+4*tv)
assert tail + 2*root(tail*F(4,10),1) + 100*eps < error
assert F(365,100000)*F(1,10000)-100*eps > F(1,4000000)


def births(price, cost, wt, contact):
    # Each column gives lower/upper bounds on exp(-birth age).
    lo, hi = wt
    n = int((lo*(1-F(1,10000))-error)/(price*cost))
    assert (n+1)*price*cost > hi+error
    u0,u1 = (U-dU,U+dU) if contact else (F(1),F(1))
    rows = []
    for j in range(1,n+1):
        need = j*price*cost
        lower = 1-(need+error)/lo
        upper = 1-(need-error)/hi
        assert F(1,10000)+4*eps < lower <= upper < 1-F(1,1000)
        rows.append((u0*(lower-4*eps),u1*upper))
    return rows


for price,z,counts in ((F(1,5),1,(3,0,2)),(F(3,100),8,(24,0,15)),
                       (F(6,1000),20,(123,1,79))):
    paired, weak, alone = (births(price,F(1,2),H,True),
                           births(price,F(1,2),L,True),
                           births(price,F(1),(I,I),False))
    assert (len(paired),len(weak),len(alone)) == counts
    print('price',float(price),'children H, L, isolated',counts)
    def score(rows):
        return tuple(sum(row[j]**z for row in rows) for j in (0,1))
    ph,pi = score(paired),score(alone)
    print('rate test',z,'paired',tuple(map(float,ph)),'alone',tuple(map(float,pi)))
    if z == 1:
        assert ph[0] > F(12,10) and pi[1] < F(75,100)
    elif z == 8:
        assert ph[1] < F(86,100) and pi[0] > F(13,10)
    else:
        assert ph[1] < F(48,100) and pi[0] > F(33,10)
