"""Compare rare-strategy growth using integer matrices and exact root signs."""
from math import lcm, isqrt
from verify_individual_entry import connected_cost, channel, b, fee, K, Q, run, z


def faster(X,Y):
    # Is tr(X)+sqrt(DX) greater than tr(Y)+sqrt(DY)?
    def spec(M):
        a,s,c,d = M
        assert min(M)>0
        return a+d,(a-d)**2+4*s*c
    tx,dx = spec(X)
    ty,dy = spec(Y)
    if tx == ty:
        return dx > dy
    if tx > ty:
        k = tx-ty
        h = dy-dx-k*k
        return h < 0 or 4*k*k*dx > h*h
    k = ty-tx
    h = dx-dy-k*k
    return h > 0 and h*h > 4*k*k*dy


def certify(fast,slow):
    # All matrices share the denominator den*scale. Work in scaled units.
    a,b1,c,d = fast
    L = (a+d+isqrt((a-d)**2+4*b1*c))//2-1
    for mat,sign in ((fast,1),(slow,-1)):
        a,b1,c,d = mat
        assert L > max(a,d)
        assert sign*((a-L)*(L-d)+b1*c) > 0


def matrices(delta):
    g = Q(1,8000)
    p,traffic = channel((0,1,0,1),(1,1,0,0),b*b)
    r,c,h,_ = run(14,p+delta)
    R,J = connected_cost(p+delta,traffic)
    assert R == r
    V = 184-c-fee*h*traffic
    A,B = (1+r)/2,(1-(1-z)*r)/2
    base = 1-g*K
    gift = (A*g*V,B*g*(1-z)*V,(1-A)*g*V,(1-B)*g*(1-z)*V)
    pool = tuple(base*x+y for x,y in zip((A,B,1-A,1-B),gift))
    full = r*(base+184*g)-g*J
    loose = base+g*V-full
    even = ((1-z)*loose+z*base)/2
    solo = (full+loose/2,even,loose/2,(1-z)*full+even)
    return pool,solo,gift


def compare(delta):
    pool,solo,gift = matrices(delta)
    den = lcm(*(x.denominator for x in pool+solo+gift))
    scale = 10**14
    P,S,T = (tuple(int(x*den)*scale for x in mat) for mat in (pool,solo,gift))
    assert faster(P,S) and not faster(S,P)
    def entry(i):
        rare = tuple(x-y*i//scale for x,y in zip(P,T))
        return faster(rare,S)
    def resist(i):
        rare = tuple(x+y*i//scale for x,y in zip(S,T))
        return faster(P,rare)
    cutoffs = []
    for test in (entry,resist):
        lo,hi = 0,scale
        assert test(lo) and not test(hi)
        while hi-lo>1:
            mid = (lo+hi)//2
            if test(mid):
                lo = mid
            else:
                hi = mid
        for i in (lo,hi,35000000):
            if test is entry:
                left,right = tuple(x-y*i//scale for x,y in zip(P,T)),S
            else:
                left,right = P,tuple(x+y*i//scale for x,y in zip(S,T))
            certify(left,right) if test(i) else certify(right,left)
        assert test(35000000) == (delta > 0)
        cutoffs.append((lo,hi))
        print(float(delta),test.__name__,lo,hi,lo/scale)
    assert cutoffs[0][1] < cutoffs[1][0]


if __name__ == "__main__":
    compare(Q(0))
    compare(Q(2,10000000))
