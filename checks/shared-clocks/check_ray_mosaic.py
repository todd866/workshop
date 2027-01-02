"""Exact finite checks. Run with Python 3 without -O."""
from fractions import Fraction as Q
from itertools import product
from math import comb

def tail(m):
    return Q(sum(comb(m,j)*3**(m-j) for j in range(m//2+1,m+1)),4**m)

def write(s,t,e):
    return s^e,s^t

def words(m):
    return product(range(2),repeat=m)

def tapes(m):
    bad=0
    for z in words(m):
        e=int(2*sum(z)>m)
        mask=tuple(v^z[0] for v in z)
        first=e^int(2*sum(mask)>m)
        assert tuple(v^first for v in mask)==z
        bad+=e*3**(m-sum(z))
        for s,t in words(2):
            assert write(s,*write(s,t,e))==(t,e)
    assert Q(bad,4**m)==tail(m)

def phases(n):
    for i in range(n):
        for rest in words(n-1):
            assert {sum(rest+(v,))%2 for v in range(2)}=={0,1}
    for a in words(n):
        for b in words(n):
            for e in range(2):
                s,t=sum(a)%2,sum(b)%2
                out=(b[0]^s^t^e,)+b[1:]
                assert sum(out)%2==s^e
                assert write(s,sum(out)%2,s^t)==(t,e)

def odds(n,p,u,e):
    prev,current=0,1
    for k in range(1,n):
        x=[1]*k+[0]*(n-k)
        up=down=launch=0
        for i in range(n):
            for r,d in product((-1,1),repeat=2):
                y=p if x[i]*x[(i+r)%n] else u
                w=(1+y-Q(x[i],16))/(8*n)
                launch+=w
                change=x[i]-x[(i+d)%n]
                up+=w*(change==1)
                down+=w*(change==-1)
        assert up==(1+u-Q(1,16)+(p-u)*(k>1)/2)/(2*n)
        assert down==(1+u)/(2*n)
        kill=e*launch
        up,down=(1-e)*up,(1-e)*down
        prev,current=current,((up+down+kill)*current-down*prev)/up
    return 1/current

if __name__=="__main__":
    for n in range(2,8):
        phases(n)
    for m in range(1,12,2):
        tapes(m)
    for n in (10,1000,10**6):
        for m in range(1,501,2):
            e=tail(m)
            q=Q(3,4)**m
            assert q/(3*(m+1)**2)<=e**2<=q
            if e<=Q(1,30720*n*n):
                print(n,m)
                break
        else:
            raise AssertionError(n)
    for n in range(4,13):
        bound=Q(1,30720*n*n)
        for p,u in [(Q(1,4),Q(1,10)),(Q(1),Q(0)),(Q(1,2),Q(1,20))]:
            for e in (Q(0),bound,Q(1,4)):
                h=odds(n,p,u,e)
                assert 0<h<=(1+n*e/8)**(1-n)
                if e<=bound:
                    assert h>Q(1,192)
    print("OK: phase orders 2-7, odd tapes 1-11, 81 stopped chains")
