"""Rational brackets and independent capped-count recursion."""
from fractions import Fraction as F


def atan_bounds(n):
    terms = [F((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(10)]
    return sum(terms),sum(terms[:-1])


def check():
    a,b = atan_bounds(5)
    c,d = atan_bounds(239)
    # Machin identity, checked by the double-angle formula twice.
    t = F(1,5)
    for _ in range(2):
        t = 2*t/(1-t*t)
    assert (t-F(1,239))/(1+t/239)==1
    assert F(31415,10000)<16*a-4*d<16*b-4*c<F(3142,1000)
    assert F(3872,1000)**2<15<F(3873,1000)**2
    for p in (F(1,170), F(589,100000)):
        zero,one = F(1),F(0)
        for n in range(1,801):
            zero,one = zero*(1-p),one*(1-p)+zero*p
            two = 1-zero-one
            mean = one+2*two
            assert mean == 2-(1-p)**(n-1)*(2+(n-2)*p)
            if n<=194:
                assert mean<F(999,1000)
            if n==208:
                x = F(1,5000)
                assert F(19,20)*(one*x+two*(2*x-x*x))>x
            if n in (560,800):
                x = F(1,10000) if n==560 else F(3,25)
                assert F(19,20)*(mean-x)*F(7,12)>1
            assert 40*n+7300 <= 39300
    print("1600 exact capped-count checks and all survival margins passed")


if __name__ == "__main__":
    check()
