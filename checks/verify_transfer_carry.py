"""Exact gate comparisons with two bills and one opportunity to read."""
from fractions import Fraction as Q
from verify_transfer_ration import distribution, kernels


def serve(z,x,y):
    z = max(z,0)
    return 1+int(y<=z-x) if x<=z else int(y<=z)


def values(f,b,a,k):
    # Units of 1/20 for equiprobable signs and 10% symmetric error.
    free = max(20*f(b),10*(f(b-a)+f(b+a)))
    t = b-k
    low,mid,high = f(t-a),f(t),f(t+a)
    paid = max(20*mid,10*(high+low),9*high+low+10*mid,high+9*low+10*mid)
    return free,paid


def check():
    count = 0
    for b in range(10):
        for k in range(b+1):
            for a in range(b+1):
                found = False
                for x in range(2*b+2):
                    for y in range(2*b+2):
                        free,paid = values(lambda z: serve(z,x,y),b,a,k)
                        bands = b-a<min(x,y)<=b-k and b<x+y<=b-k+a
                        assert (paid>free)==bands
                        if bands:
                            assert (free,paid)==(20,28)
                            found = True
                        count += 1
                assert found==(k<a and b+k+2<=3*a)
    print(count,"small cases")
    p,n = distribution(kernels(),(0,0),12,0,1,252)
    support = [(x,w) for x,w in enumerate(p) if w]
    assert sum(p)==n
    b = 36
    for a in (12,13,16,24):
        for k in (0,1,4):
            known = hidden = fixed_known = fixed_hidden = 0
            for x,u in support:
                for y,v in support:
                    free,paid = values(lambda z: serve(z,x,y),b,a,k)
                    fixed_known += u*v*(paid-free)
                    known += u*v*max(0,paid-free)
                free,paid = values(lambda z: sum(v*serve(z,x,y) for y,v in support),b,a,k)
                fixed_hidden += u*(paid-free)
                hidden += u*max(0,paid-free)
            print(a,k,*(float(Q(w,20*n*n)) for w in (known,hidden,fixed_known,fixed_hidden)))
            if a==12:
                assert known==0
    for y in (12,30):
        free,paid = values(lambda z: serve(z,30,y),36,12,1)
        assert free>=paid
    assert values(lambda z: serve(z,30,12)+serve(z,30,30),36,12,1)==(40,48)
    assert values(lambda z: serve(z,24,24),36,13,1)==(20,28)


if __name__ == "__main__":
    check()
