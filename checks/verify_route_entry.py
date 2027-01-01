"""Exact entry from arbitrary mixtures, using the previous channel replay."""
from verify_route_diversity import channel, fourth, b, fee, K, Q, run, m, z

p,traffic = channel((0,1,0,1),(1,1,0,0),b*b)
w = 184*m


def check(delta):
    r,c,h,_ = run(14,p+delta)
    value = 184-c-fee*h*traffic
    u,v = value-K,(1-z)*value-K
    A,B = (1+r)/2,(1-(1-z)*r)/2
    alpha = B*(u-w)+(1-A)*(v-w)
    beta = (A*u-w)*(w-(1-B)*v)+B*(1-A)*u*v
    _,messages,net = fourth(delta)
    assert messages == traffic and net == alpha/(B+1-A)
    assert 0 < A < 1 and 0 < B < 1 and 0 < v < w < u
    assert beta > 0 and (alpha > 0) == (delta == 0)
    root = -alpha/beta
    print('intercept, slope, root',float(alpha),float(beta),float(root))
    for g in (Q(1,1000000),Q(1,1000),Q(1),abs(root)):
        a,b1 = A*(1+g*u),B*(1+g*v)
        c1,d = (1-A)*(1+g*u),(1-B)*(1+g*v)
        L = 1+g*w
        gap = (a-L)*(L-d)+b1*c1
        assert gap == g*(alpha+g*beta) and L>d
        # Compare the two extreme starting mixtures over two generations.
        for x,y in ((1,0),(0,1)):
            X,Y = a*x+b1*y,c1*x+d*y
            base = (L-d)*x+b1*y
            later = (L-d)*(a*X+b1*Y)+b1*(c1*X+d*Y)
            assert later - L*L*base == gap*((a+L)*x+b1*y)
            assert (later > L*L*base) == (g > root)
    return root


assert check(Q(0)) < 0
assert Q(1,1000000) < check(Q(2,10000000)) < Q(1,1000)
