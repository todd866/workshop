"""Directed integer bounds on loss by generation 100, with iid family draws."""
from verify_mixed_persistence import Q, patch, col

SCALE = 10**14
A,B = 10015,10000


def envelope():
    totals = [col(patch(payer,j,Q(1,100)),i)
              for payer in (True,False) for j in range(5) for i in range(2)]
    assert min(totals)>0 and B*max(totals) < A*min(totals)


def row(n,i,a,b,up):
    # Binomial(n, a*i/(a*i + b*(n-i))). Round each mass outwards.
    x,y = a*i,b*(n-i)
    den = (x+y)**n
    mass = y**n
    out = []
    total = 0
    for j in range(n+1):
        total += mass
        out.append((mass*SCALE + up*(den-1))//den)
        if j<n:
            mass = mass*(n-j)*x//((j+1)*y)
    assert total == den
    return out


def loss(n,up):
    a,b = (B,A) if up else (A,B)
    rows = [row(n,i,a,b,up) for i in range(1,n)]
    v = [SCALE]+[0]*n
    for _ in range(100):
        v = [SCALE]+[min(SCALE,(sum(x*y for x,y in zip(r,v,strict=True))
                               + up*(SCALE-1))//SCALE) for r in rows]+[0]
    return v


def trial(n):
    lower,upper = loss(n,False),loss(n,True)
    for i in (1,n//2):
        lo = max(0,SCALE-upper[i]-upper[n-i])
        hi = SCALE-lower[i]-lower[n-i]
        assert lo <= hi
        if i == 1:
            assert 18*SCALE <= 1000*lo and 1000*hi < 24*SCALE
        elif n <= 250:
            assert 100*hi < 95*SCALE
        elif n == 300:
            assert 100*lo < 95*SCALE < 100*hi
        else:
            assert 100*lo > 95*SCALE
        print(n,i,lo/SCALE,hi/SCALE)


if __name__ == '__main__':
    envelope()
    for n in (100,250,300,310):
        trial(n)
