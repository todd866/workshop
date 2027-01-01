"""A finite window of paid reports, with stale decisions charged."""
from verify_echo_residence import weights,endpoint,W,m,r,L,Q,bound
from verify_echo_witness import silence

p=silence(2)
rho=98*(W+m[3][0])/(100*(W+min(min(row) for row in m)))
eta=98*r/4
fixed=max(bound(k,1/L,k*k//4)[0] for k in range(2,100,2))
u,v,w=weights(6,L)
A=4*w*(1-r)*L/100
B=4*(u+2*v-2*min(0,u-46*v))
base=6*u+9*v-endpoint(u,v,w,98)/20000


def lower(n):
    decay=p*rho
    old=p*decay**(n-1)
    new=p*eta*(1-decay**(n-1))/(1-decay)
    return (base-A*new)/(1-A+A*old+B*n*(1-p))


if __name__ == "__main__":
    assert 0<A<1 and B>0 and 0<p*rho<1
    assert p<Q(406,1000) and p*rho<Q(399,1000)
    assert p*eta<Q(43,10**6)
    assert base>Q(1547,10**6) and A>Q(665,1000)
    assert 7*B*(1-p)<Q(437,100000)
    assert fixed<Q(4288,10**6)<Q(4400,10**6)<lower(7)
    assert [n for n in range(1,51) if lower(n)>fixed]==list(range(5,25))
    assert max(range(1,51),key=lower)==7
    assert base/(1-A+B*51*(1-p))<fixed
    # One price per restrictive decision, inclusive of stale reports.
    price=(1-fixed/lower(7))/(7*(1-p))
    assert price>Q(69,10000)
    print("fixed upper",float(fixed),"price",float(price))
    for n in (1,4,5,7,24,25):
        print(n,float(lower(n)))
