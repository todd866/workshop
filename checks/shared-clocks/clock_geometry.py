"""Rational enclosures for conditional mode selection in CLOCK_GEOMETRY.md."""
from collections import defaultdict
from fractions import Fraction as Q
from math import comb, factorial, isqrt, prod


def radical_sum(m, n):
    # Coefficients of 1,sqrt(2),sqrt(3),sqrt(5) for E[(sqrt S - 1)_+].
    w = defaultdict(Q)
    w[1] = -1
    d = m-2
    assert d in (0,1)
    for k in range(n+1):
        coeff = (-1)**k * comb(n,k) * (m-1)**n
        # Add the low-simplex correction.
        if k <= d*n:
            w[1] += Q(coeff, factorial(n+k)*(2*(n+k)+1))
        # Translate k coordinates of Y=1-X by one and expand their powers.
        j = n-k
        if j:
            for l in range(d*k+1):
                p = n+d*j+l
                factor = Q(coeff*comb(d*k,l)*(2*j)**p,prod(2*i+1 for i in range(1,p+1)))
                if j==4:
                    w[1] += 2*factor
                else:
                    w[j] += factor
    return {k:v/(n*(n+1)**2) for k,v in w.items() if v}


def scores(mode,n):
    m = 2 if mode=='shared' else mode
    d=m-2
    volume = sum(Q((-1)**k*comb(n,k)*(m-1)**n, factorial(n+k)) for k in range(d*n+1))
    binary = (1-volume)/n
    w = radical_sum(m,n)
    if mode == 'shared':
        # 1/4 independent, 3/4 common magnitude. Both have E[X_j]=1/2.
        binary = binary/4 + Q(3*(n-1),4*n*n)
        w = defaultdict(Q,{k:v/4 for k,v in w.items()})
        coef = Q(3,4*n*(n+1)**2)
        w[1] += coef*(Q(1,3*n)-1)
        w[1 if n==4 else n] += coef*Q(4 if n==4 else 2,3)
    scale=10**16
    lo=hi=Q(0)
    for k,v in w.items():
        root=isqrt(k*scale**2)
        a,b=Q(root,scale),Q(root+(root*root!=k*scale**2),scale)
        lo+=min(a*v,b*v)
        hi+=max(a*v,b*v)
    assert hi-lo < Q(1,10**12)
    return binary,lo,hi


def certify(mode,best):
    m=3 if mode==3 else 2
    cap=6 if m==3 else 5
    rows=[scores(mode,n) for n in range(1,cap)]
    success,lower,_=rows[best-1]
    for n,(b,lo,hi) in enumerate(rows,1):
        if n!=best:
            assert b<success and hi<lower
        print(mode,n,b, f'{float(lo):.10f}')
    if mode=='shared':
        # At n=4 use explicit value. For all n>=5 use the tail.
        assert success==Q(1,4)
    assert Q(1,cap) < success
    assert Q(1,4*m*(cap+1)**2) < lower
    print('Certified unique winner',best,'for both scores.')


if __name__=='__main__':
    for mode,best in [(2,3),('shared',2),(3,4)]:
        certify(mode,best)
