"""Fresh contests after a one-entry change. All arithmetic is rational."""
from verify_echo_continuity import rows,Q,product

def advance(q,v,w):
    nxt=[Q(0)]*8
    error=Q(0)
    for i,mass in enumerate(v):
        r,old=divmod(i,4)
        for s in range(4):
            d=(s^old).bit_count()
            for j,weight in rows[4*r+s]:
                y,end=divmod(j,4)
                m=2*int(end==0)+y
                p=mass*q**d*(1-q)**(2-d)*weight/8192
                nxt[4*((w>>m)&1)+end]+=p
                error+=p*((s==3*(1-r))!=(m==3))
    return nxt,error

def state(a,b):
    return [Q(x)/4 for x in (1,a,a,b,0,1-a,1-a,1-b)]


def check(q,coeff,divisor):
    # The mass vector and every output are affine in a,b. Three
    # noncollinear inputs determine the map. Also check the fourth.
    u,v,w,x,y,z,d,left,right=coeff
    base=advance(q,state(0,0),3)[1]
    for a,b in product((0,1),repeat=2):
        out,e=advance(q,state(a,b),2)
        assert out == state(Q(u+v*a+w*b,d),Q(x+y*a+z*b,d))
        assert base-e == Q(left*a-right*b,divisor)
    resident=state(0,0)
    assert advance(q,resident,3) == (resident,base)
    first,e=advance(q,resident,2)
    assert e == base
    delta=(base-advance(q,first,2)[1])/2
    up=(1+delta)/2
    # First-step equations for all interior population counts.
    for size in (2,10,100):
        ratio=(1-up)/up
        f=[(1-ratio**i)/(1-ratio**size) for i in range(size+1)]
        assert f[0]==0 and f[-1]==1
        assert all(f[i]==up*f[i+1]+(1-up)*f[i-1] for i in range(1,size))
        assert (f[1]-Q(1,size))*delta>0
        print(q,size,float(f[1]),float(delta))


if __name__ == "__main__":
    check(Q(13,32),(262711,-1134,567,229321,1134,31689,524288,80814,84855),4194304)
    check(Q(3,8),(16447,-126,63,13633,126,2625,32768,5022,7911),262144)
