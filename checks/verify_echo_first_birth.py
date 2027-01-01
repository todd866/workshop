"""Exact first-birth certificates for all pre-hit populations of size 100."""
from verify_echo_sponsor import game, Q
from math import factorial


def offspring(b,c,N,m,W,r):
    # Post-selection counts before normalisation. Sampling partners with
    # replacement matches the expected-payoff law in EchoLinkage.
    a,x,y=[int(n*(N*W+(N-c)*row[0]+c*row[2]))
           for n,row in zip((N-b-c,b,c),m)]
    total=a+x+y
    den=r.denominator*total**2
    hit=r.numerator*x*y
    reset=x*total*r.denominator-hit
    pay=y*total*r.denominator-hit
    return den-reset-pay-hit,reset,pay,hit


def check_kernel(N,b,c,law,lo,hi):
    den=sum(law)
    a,x,y,h=law
    assert min(law)>=0 and den>0
    safe=den-h
    mass=den**N
    first=mass-safe**N
    left=N*(N-1)*x*y*safe**(N-2)
    if N<=8:
        # Independent multinomial sum over every no-hit outcome.
        survive=pairs=0
        for i in range(N+1):
            for j in range(N-i+1):
                k=N-i-j
                count=factorial(N)//(factorial(i)*factorial(j)*factorial(k))
                w=count*x**i*y**j*a**k
                survive+=w
                pairs+=i*j*w
        assert first+survive==mass and pairs==left
    if N==100:
        now=b*c*mass
        assert 1000*left<=991*now
        assert lo*(now-left)<=10**9*first<=hi*(now-left)
    return first,left


if __name__ == "__main__":
    m=game(900000000)
    W=2**44-3378606768128
    assert W==14213579276288 and m[3][0]==122633676
    r=m[3][0]/(2*(W+m[3][0]))
    for mix,lo,hi in [(r,4266,4346),(4*r,16530,17362)]:
        for N in (*range(2,9),100):
            checked=0
            for b in range(N+1):
                for c in range(N-b+1):
                    law=offspring(b,c,N,m,W,mix)
                    first,left=check_kernel(N,b,c,law,lo,hi)
                    if b*c==0:
                        assert first==left==0
                    checked+=1
            print(N,checked)
        assert checked==5151
        print("mixing",mix,"bounds per initial pair",lo,hi,"per billion")
    assert Q(991,1000)**2000 < Q(1,10**7)
    assert 4266*(1-Q(991,1000)**2000)>4265
    assert 16530*5>19*4346
