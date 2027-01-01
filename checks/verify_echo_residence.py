"""Exact drift certificates for post-assembly abundance."""
from verify_echo_sponsor import game,Q
from itertools import product
from math import prod

W=2**44-3378606768128
m=game(900000000)
r=m[3][0]/(2*(W+m[3][0]))
L=Q(W+min(min(row) for row in m),W+max(max(row) for row in m))


def weights(k,h,variance=0):
    M=100-k
    a=M*h/100
    b=(M*(M-1)+variance)*h*h/10000
    f=(k*M-variance)*h/200
    e=(1-r)*a
    c=M*r*h*h/10000
    w=1/(1-e-c/(1-b))
    v=w*c/(1-b)
    u=v*f/(1-a)
    assert min(u,v,w-v)>0
    assert u*(1-a)==v*f and v*(1-b)==w*c and w-v-w*e==1
    return u,v,w


def endpoint(u,v,w,M):
    # V = u S + v P + (w-v) D with S <= 200, P <= 10000, D <= 100.
    rho=M*(W+m[3][0])/(100*(W+min(min(row) for row in m)))
    assert 0<rho<1
    # Starting with no double type, E[D] <= M*r/(4*(1-rho)).
    cap=M*r/(4*(1-rho))
    return 200*u+10000*v+cap*(w-v)


def bound(k,h,j):
    u,v,w=weights(k,h)
    return u*k+v*j,endpoint(u,v,w,100-k)


def check_moments():
    # Three independent births and two arrivals. Both traits may be
    # inherited by one child. Direct enumeration includes that diagonal.
    for z in [(1,2,3,4),(4,1,5,0),(0,0,0,10)]:
        a,b,c,d=[Q(n,10) for n in z]
        x,y=b+d,c+d
        both=(1-r)*d+r*x*y
        law=[1-x-y+both,x-both,y-both,both]
        for batches in [[(1,1)],[(2,0),(0,2)]]:
            S=P=D=Q(0)
            for seq in product(range(4),repeat=3):
                p=prod(law[i] for i in seq)/len(batches)
                for i,j in batches:
                    X=i+sum(t%2 for t in seq)
                    Y=j+sum(t//2 for t in seq)
                    S+=p*(X+Y)
                    P+=p*X*Y
                    D+=p*seq.count(3)
            assert S==3*(x+y)+2 and D==3*both
            assert P==6*x*y+D+3*(x+y)+int(len(batches)==1)


if __name__ == "__main__":
    check_moments()
    for balanced in (False,True):
        prev=None
        for k in range(2,100,2):
            j=k*k//4 if balanced else 0
            low,size=bound(k,L,j)
            high,_=bound(k,1/L,j)
            assert 0<low<=high
            if prev is not None:
                assert high<prev
            prev=low-size/1000
            if balanced and k>=4:
                assert low-size/20000>bound(k,1/L,0)[0]
            if k in (2,4,6,98):
                print(balanced,k,float(low),float(high),float(size))
