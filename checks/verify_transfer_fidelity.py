"""Compare the local cost barrier with a finite-fidelity witness."""
from fractions import Fraction as Q
from verify_transfer_persistence import sums, SCALE


def check():
    s,p = Q(1,7),Q(3,4)
    rho = 2*p-1
    a = Q(12,1000)
    assert rho*s*(s+Q(1,40))<a
    assert rho*s*s==Q(1,98)
    # A cheaper schedule allows a small move to pay.
    assert rho*s*s-Q(5,1000)-Q(1,20)*(rho*s+s*s)>0
    # Reuse the prior window bound at 1% overhead, above the actual fee.
    q = Q(729,1000)
    assert a*q<Q(1,100)
    depth = 16
    lo,_ = sums(depth)
    bound = sum(w*p**j*(1-p)**(depth-j) for j,w in enumerate(lo))/SCALE
    assert bound>Q(18,100000)
    print("witness lower bound",float(bound),"cost",a*q)
    count = 0
    for i in range(1,21):
        q = s*i/20
        for j in range(-20,21):
            z = q*j/20
            x = s*q*(z+s)/(1+s*z)
            assert s*q*(s-q)<=x<=s*q*(s+q)
            for price in (0,Q(1,200),a):
                cleared = 1-x*x-(1+price*q)*(1-rho*x)
                assert cleared>=q*(rho*s*s-price-q*(rho*s+s*s))
                if rho*s*(s+q)<price:
                    assert 1+rho*x<1+price*q
                count += 1
    print(count,"rational cases")


if __name__ == "__main__":
    check()
