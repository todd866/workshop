"""Exact checks for KIT_KIN.md. Run with python3 -B kit_kin.py."""
from fractions import Fraction as Q

# Net output table in KIT_KIN.md, ordered JJ, JP, PJ, PP.
A, B, C, D = map(Q, (224, 110, 225, 140))


def step(k, x, y, z):
    """Ordered symmetric pairs (x,y,y,z), with integer-scaled returns."""
    u = (1-k)*(A*x+B*y)
    v = (C-k*B)*y+D*z
    Z = A*x+(B+C)*y+D*z
    if not u+v:
        assert k == x == 1
        return x, y, z
    a, b, c = k*A*x+u*u/(u+v), k*B*y+u*v/(u+v), v*v/(u+v)
    assert a+b == A*x+B*y and b+c == C*y+D*z
    assert a+2*b+c == Z and min(a,b,c) >= 0
    assert (a-k*A*x)*c == (b-k*B*y)**2
    return a/Z, b/Z, c/Z


def poly(k, w):
    return (C-w)*(w-B)*w*(w-k*A)-(A-w)*(w-D)*(w-k*B)**2


def ratios(k, q, h):
    u, v = (1-k)*(A*q+B), C+D*h-k*B
    Y = k*B+u*v/(u+v)
    return (A*q+B)/Y-1, (C+D*h)/Y-1


def state(w):
    q, h = (w-B)/(A-w), (C-w)/(w-D)
    y = 1/(q+2+h)
    return q*y, y, h*y


def bracket(k, left, right, increasing=True):
    a, b = Q(left), Q(right)
    sign = 1 if increasing else -1
    assert sign*poly(k, a) < 0 < sign*poly(k, b)
    for _ in range(55):
        m = (a+b)/2
        if sign*poly(k, m) > 0:
            b = m
        else:
            a = m
    assert sign*poly(k, a) <= 0 <= sign*poly(k, b)
    return a, b


def check():
    count = 0
    for i in range(17):
        k = Q(i,16)
        for X in range(21):
            for Y in range((20-X)//2+1):
                x, y, z = Q(X,20), Q(Y,20), Q(20-X-2*Y,20)
                a, b, c = step(k, x, y, z)
                if x == 0 and y:
                    assert (a > 0) == (k < 1)
                    assert a+b < y
                if y and k < 1:
                    assert (a/b, c/b) == ratios(k, x/y, z/y)
                count += 1
    for k, expected in [(Q(5,8), [0,-5832225,12019455,2145024]),
                        (Q(3,4), [-9996000,-47436900,-20600580,1430016])]:
        # The quartic terms in poly cancel. Four exact values fix the cubic.
        for t in range(4):
            assert (1+t)**3*poly(k, (D+A*t)/(1+t)) == sum(
                coef*t**i for i,coef in enumerate(expected))
    w = Q(8800,53)
    assert poly(Q(5,8),w) == 0
    assert step(Q(5,8), *state(w)) == state(w)
    print(count, "pair tables. At 5/8, shared fraction =", sum(state(w)[:2]))
    for k, l, r, inc, p in [(Q(78,125),140,150,False,19741),
                            (Q(78,125),150,224,True,351598),
                            (Q(3,4),168,224,True,956635),
                            (Q(9,10),202,224,True,993397)]:
        a,b = bracket(k,l,r,inc)
        lo,hi = (sum(state(w)[:2]) for w in (a,b))
        assert Q(p,10**6) < lo < hi < Q(p+1,10**6)
        print(k, "mean", float(a), "shared fraction", float(lo))
    for q,h,up in [(Q(47,100),Q(313,25),True),(Q(89,250),Q(100000),False)]:
        q1,h1 = ratios(Q(78,125),q,h)
        assert (q1 > q and h1 < h) if up else (q1 < q and h1 > h)
    print("Opposite invariant regions at 78/125 checked.")


if __name__ == "__main__":
    check()
