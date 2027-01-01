"""Exact finite checks for KIT_NEIGHBOURS.md. Python 3.10+, no simulation."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from functools import cache

import kit_freight as K

if not __debug__:
    raise RuntimeError("enable assertions")
RULES = range(64)
W = 46
X = 1296
M = 240
SLOW, FAST = '00001110011', '00011000111'


@cache
def arm(role, m):
    return K.evaluate(K.N,role,m)


def payout(own, left, right):
    """Integer units of 5/27. Each site plays opposite roles on two bonds."""
    sent = arm(0,own%8)[0]+arm(1,own//8)[0]
    deliveries = arm(0,left%8)[1]+arm(1,right//8)[1]
    return 180-sent+3*deliveries


def check_contacts():
    # Reuse the physical launch check, then condition on the three equally
    # frequent starts. Each independent side test uses both active copiers.
    K.ORDERS.update({(K.N,x): K.path(x,K.N) for x in K.BANKS})
    K.launches()
    assert F(45,81)/3/M == F(1,X)
    for s in K.SIDES:
        print("role",s,[arm(s,m) for m in range(8)])
    # Check each pair of masks on a bond sharing ONE start, including
    # dependence between the two realised outputs. Failed launches return 0.
    for l,r in product(range(8),repeat=2):
        gross = [0,0]
        for x in K.BANKS:
            moves = K.ORDERS[K.N,x]
            tray = [0,0]
            work = [0,0]
            for i,b in moves:
                work[i] += 3*tray[1-i]
                tray[1-i] = 0
                if K.on((l,r)[i],b):
                    tray[i] = 1
                else:
                    work[i] += 1
            for i in K.SIDES:
                assert 0 <= work[i] <= M//2
                gross[i] += work[i]
        assert gross == [90-arm(0,l)[0]+3*arm(1,r)[1],
                         90-arm(1,r)[0]+3*arm(0,l)[1]]
    assert all(0 <= payout(i,j,k) < X for i,j,k in product(RULES, repeat=3))


@cache
def contrasts(w,p):
    base = payout(p,p,p)
    a = payout(w,p,p)-base
    l = payout(p,w,p)-base
    r = payout(p,p,w)-base
    for u,v,t in product((0,1),repeat=3):
        assert payout(w if u else p,w if v else p,w if t else p) == base+a*u+l*v+r*t
    return a,l,r


def direct(z,w,p):
    """Sum literal vacancy lotteries in units 1/(2*n*X), keeping direction."""
    v = [w if i else p for i in z]
    n = len(z)
    scores = [payout(v[i],v[i-1],v[(i+1)%n]) for i in range(n)]
    up = down = 0
    for i,old in enumerate(z):
        j,h = i-1,(i+1)%n
        for u,r in ((j,h),(h,j)):
            weight = X+scores[u]-scores[r]
            assert 0 < weight < 2*X
            if old < z[u]:
                up += weight
            if old > z[u]:
                down += weight
    return up,down


def geometry(z):
    n=len(z)
    d=[z[i]-z[(i+2)%n] for i in range(n)]
    return sum(a*a for a in d),sum(a*d[i-1] for i,a in enumerate(d))


def spatial():
    assert contrasts(W,0) == (-120,180,177)
    cnt = 0
    for n in range(7,15):
        for z in product((0,1), repeat=n):
            c,t = geometry(z)
            up,down = direct(z,W,0)
            assert abs(2*t) <= c and up-down == -120*c+357*t
            assert (2*t == c) == all(z[i-1]-z[(i+3)%n] == z[i]-z[(i+2)%n]
                                     for i in range(n) if z[i]!=z[(i+2)%n])
            cnt += 1
    assert geometry(tuple(map(int,'000111000111'))) == (8,4)
    assert geometry(tuple(map(int,'001001001'))) == (6,-3)
    assert geometry(tuple(map(int,'01010101'))) == (0,0)
    def triples(s):
        return Counter((s+s)[i:i+3] for i in range(len(s)))
    assert triples(SLOW) == triples(FAST)
    for word,answer in ((SLOW,-82),(FAST,37)):
        z = tuple(map(int,word))
        up,down = direct(z,W,0)
        assert up-down == 3*answer
        print(word,geometry(z),"expected count change",F(up-down,2*X*len(z)))
    print(cnt, "arbitrary binary rings")

def rates(n,i,w,p):
    a,l,r = contrasts(w,p)
    c,d,u,v = X+a,X-a,2*(X+a)+l+r,2*(X-a)-l-r
    return {1:(2*c,2*X),2:(u,2*d),n-2:(2*c,v),n-1:(2*X,2*d)}.get(i,(u,v))


def probability(n,w,p):
    prod = den = F(1)
    for i in range(1,n):
        up,down = rates(n,i,w,p)
        assert min(up,down) > 0
        prod *= F(down,up)
        den += prod
    a,l,r = contrasts(w,p)
    j = 2*a+l+r
    if j:
        c,d = X+a,X-a
        power = F(2*X-j,2*X+j)**(n-4)
        assert den == 1 + F(X,c) + F(X*d,j*c)*(1-power) + F(d*(X+d),c*c)*power
    return 1/den


def fronts():
    opponents = [(W,p) for p in RULES if p != W]
    path = [(2,0),(6,2),(14,6),(46,14)]
    hardest = []
    tested = 0
    for w,p in opponents+path:
        a,l,r = contrasts(w,p)
        assert 2*a+l+r > 0
        if w == W:
            assert 29*a+10*(l+r) >= 0
            if 29*a+10*(l+r) == 0:
                hardest.append(p)
        for n in range(7,20):
            for i in range(1,n):
                z = (1,)*i+(0,)*(n-i)
                assert direct(z,w,p) == rates(n,i,w,p)
                assert direct(z,p,w) == rates(n,n-i,w,p)[::-1]
                tested += 2
            if n>=9:
                assert n*probability(n,w,p) > 1
        assert 1/probability(10,w,p) - 1/probability(9,w,p) < 1
    assert hardest == [38]
    print(tested,"oriented block comparisons")
    for n,expected in [(7,31),(8,40),(9,63),(32,63)]:
        count = sum(n*probability(n,W,p)>1 for _,p in opponents)
        assert count == expected
        print("n",n,"favoured",count,"vs hoarder",float(probability(n,W,0)),
              "reverse",float(probability(n,0,W)))
    assert all(n*probability(n,W,0)<1 for n in (7,8))
    # Direct imitation compares adjacent contestants instead of distance two.
    for n in range(7,20):
        for i in range(1,n):
            z = [W]*i+[0]*(n-i)
            earned = [payout(z[j],z[j-1],z[(j+1)%n]) for j in range(n)]
            assert earned[0]<earned[-1] and earned[i-1]<earned[i]


if __name__ == '__main__':
    check_contacts()
    spatial()
    fronts()
