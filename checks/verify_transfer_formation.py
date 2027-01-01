"""Check search and maintenance deviations using exact expected rewards."""
from fractions import Fraction as Q
from verify_transfer_consent import table, distribution, kernels


def check():
    p,n = distribution(kernels(),(0,0),12,0,1,252)
    b,c = 36,Q(23,100)
    s,m,g,_,_ = table(p,n,b)
    S,T = g-c,c+m/2
    offers = {}
    for x,u in enumerate(p):
        if u:
            first = int(x<=2*b)
            second = sum(v for y,v in enumerate(p) if x+(y if y<=2*b else 0)<=2*b)
            offers[x] = (first+Q(second,n))/2-c
    assert sum(p[x]*offers[x] for x in offers) == n*(s+S)
    assert max(int(x<=b)-w for x,w in offers.items()) == T
    count = 0
    for d in (Q(95,100),Q(97,100),Q(99,100)):
        for h,v in ((1,0),(Q(99,100),0),(1,1)):
            a = 1-d*h
            for j in range(11):
                k = Q(j,1000)
                lo,hi = k*a/(d*S),(h-v)*(S+k)/T-a/d
                assert (lo<=hi) == (T*a<=d*(h-v)*S)
                for r in {lo,hi,Q(0),Q(1),Q(3,200),Q(1,20)}:
                    if not 0<=r<=1:
                        continue
                    z = (S+k)/(a+d*r)
                    I = (s-k+d*r*z)/(1-d)
                    L = I+z
                    assert L == s+S+d*(h*L+(1-h)*I)
                    assert I == s-k+d*(r*L+(1-r)*I)
                    enter = I-(s+d*I)
                    stay = min(w+d*(h*L+(1-h)*I)-int(x<=b)-d*(v*L+(1-v)*I)
                               for x,w in offers.items())
                    assert (enter>=0)==(r>=lo)
                    assert (stay>=0)==(r<=hi)
                    assert enter*(a+d*r)==d*r*S-k*a
                    if (d,h,v,r)==(Q(97,100),1,0,Q(3,200)) and j in (0,4,10):
                        print(j,float(enter),float(stay),float(lo),float(hi))
                    count += 1
    print(count,"settings,",len(offers),"claims")


if __name__ == "__main__":
    check()
