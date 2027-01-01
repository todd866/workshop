"""Integer bounds on mean time to first assembly under recurrent arrivals."""
from verify_echo_first_birth import offspring, game, Q
from math import ceil


def kernels():
    m=game(900000000)
    W=2**44-3378606768128
    r=m[3][0]/(2*(W+m[3][0]))
    laws=[]
    for b in range(101):
        for c in range(101-b):
            law=offspring(b,c,100,m,W,r)
            den=sum(law)
            _,x,y,h=law
            laws.append((b+c,b*c,den,x+y,x*y,den-h))
    return r,laws


def bounds(k,r,laws):
    M=100-k
    # Trial potential C - M/2 times the single count - pair count.
    # The choice affects tightness only. Check every one-step inequality.
    C=ceil(Q(1001*(10000-M*(M-1)),1000*M)/r)
    assert C>50*M+2500
    scale=10**6
    intervals=[]
    for paired in (0,k*k//4):
        low,high=C*scale,0
        for s,p,den,xy,prod,safe in laws:
            mass=den**M
            # Conditional on no hit, offspring single probabilities
            # are x/safe and y/safe. Weight by survival before averaging.
            future=((C-M*k//2-paired)*safe**2
                    -(M*50)*xy*safe-M*(M-1)*prod)*safe**(M-2)
            drift=(C-M*s//2-p)*mass-future
            floor=drift*scale//mass
            low=min(low,floor)
            high=max(high,floor+1)
        assert 0<low<=high
        intervals.append((Q(C*scale,high),Q(C*scale,low)))
    return intervals


if __name__ == "__main__":
    r,laws=kernels()
    assert len(laws)==5151
    table={k:bounds(k,r,laws) for k in range(2,100,2)}
    for k,(single,balanced) in table.items():
        assert balanced[1]<single[0]
        if k!=6:
            assert all(table[6][i][1]<table[k][i][0] for i in (0,1))
        if k!=2:
            assert all(2*table[2][i][1]<k*table[k][i][0] for i in (0,1))
        if k!=4:
            assert all(54*table[4][i][1]<(50+k)*table[k][i][0] for i in (0,1))
        if k in (2,4,6,8,10,50,98):
            print(k,[(int(l),ceil(u)) for l,u in (single,balanced)])
    print("checked",len(table)*2*len(laws),"state and supply combinations")
