"""Exact crossing certificates for two positive two-class growth matrices."""
from verify_local_contest import col, setup, Q, wins, other


def mul(x,y):
    z = [Q(0)]*(len(x)+len(y)-1)
    for i,a in enumerate(x):
        for j,b in enumerate(y):
            z[i+j] += a*b
    return z


def minor(a,b,c,d):
    return [x-y for x,y in zip(mul(a,d),mul(b,c),strict=True)]


def polynomial(m,D):
    a,b,c,d = m
    x,y = D
    assert min(m)>0 and min(D)>0
    return [1,x+y,x*y], [-a-d,-a*y-d*x], [a*d-b*c]


def resultant(X,Y):
    a,b,c = X
    d,e,f = Y
    u,v,w = minor(a,c,d,f),minor(a,b,d,e),minor(b,c,e,f)
    return minor(u,v,w,u)


def scaled(m,D,k):
    return tuple(v/(1+k*D[i%2]) for i,v in enumerate(m))


def trial(payer,shared):
    P,S,T,cost = setup(Q(2,10000000),Q(25,10000000))
    C = tuple(p-25*d for p,d in zip(P,cost))
    a,b = Q(1,2**26),Q(1,2)
    x,y,t = (C,S,-a*other(4,b)) if payer else (S,C,b*other(4,a))
    m = tuple(v+t*g for v,g in zip(x,T))
    U = tuple(col(y,i) for i in range(2))
    D = tuple((col(x,i)+4*U[i])/5 for i in range(2))
    if shared:
        D = U
    coeff = resultant(polynomial(m,D),polynomial(y,U))
    assert len(coeff) == 5 and coeff[0] > 0 and max(coeff[1:]) < 0

    def entry(k):
        return wins(scaled(m,D,k),scaled(y,U,k))

    def evaluate(k):
        return sum(v*k**i for i,v in enumerate(coeff))

    assert entry(Q(0)) == payer
    lo,hi = 0,1000000
    while hi-lo > 1:
        mid = (lo+hi)//2
        if evaluate(Q(mid,1000000)) > 0:
            lo = mid
        else:
            hi = mid
    left,right = Q(lo,1000000),Q(hi,1000000)
    assert evaluate(left) > 0 > evaluate(right)
    assert entry(left) == payer and entry(right) != payer
    print("class" if shared else "patch", "payer" if payer else "rival",lo,hi)
    return lo,hi


if __name__ == '__main__':
    for shared in (False,True):
        assert trial(False,shared)[1] < trial(True,shared)[0]
