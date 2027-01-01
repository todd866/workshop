"""Backward conditional rewards, checked against the existing forward replay."""
from functools import lru_cache
from verify_route_diversity import channel, b, fee, K, Q, run, m, z


def connected_cost(miss, traffic):
    # A failed hop sent all four copies with no receipt. Condition on delivery.
    hop = fee*(traffic-4*miss)/(1-miss)

    @lru_cache(None)
    def visit(t, bit, mask):
        # Probability of eventual connection and cost weighted by its indicator.
        if mask.bit_count() == 3:
            return Q(1),Q(0)
        if bit == 16:
            if t == 1:
                return Q(0),Q(0)
            move = Q(0) if mask & 1 else Q(1,4)
            options = [(1-move,t-1,2,mask,1,0)]
            if move:
                options.append((move,t-1,2,mask>>1,2,0))
        elif mask & bit:
            options = [(1,t,bit*2,mask,1,0)]
        else:
            options = [(Q(1,2),t,bit*2,mask|win,1,1) for win in (0,bit)]
        r = cost = Q(0)
        for chance,rounds,nxt,held,hops,attempt in options:
            w = chance*(1-miss)**hops
            R,C = visit(rounds,nxt,held)
            r += w*R
            cost += w*(C+R*(attempt+hops*hop))
        return r,cost
    return visit(14,2,0)


def test(delta):
    p,traffic = channel((0,1,0,1),(1,1,0,0),b*b)
    miss = p+delta
    r,c,h,_ = run(14,miss)
    R,J = connected_cost(miss,traffic)
    C = c+h*fee*traffic
    assert r == R and 0 < J < C
    V = 184-C
    u,v,w = V-K,(1-z)*V-K,184*m
    A,B = (1+r)/2,(1-(1-z)*r)/2
    alpha = B*(u-w)+(1-A)*(v-w)
    beta = (A*u-w)*(w-(1-B)*v)+B*(1-A)*u*v
    odd = (r*C-J)/2
    even = -(1-z)*(odd+z*r*V/2)
    correction = (w-v)*odd+(u-w)*even
    new = beta+correction
    assert 0 < new < beta and 0 < v < w < u
    assert (alpha > 0) == (delta == 0)
    g = Q(1,8000)
    if delta:
        assert 0 < -alpha/beta < g < -alpha/new < 1
        individual = -(alpha+g*beta)/(g*correction)
        assert 0 < individual < 1
        print('critical pooled fraction',float(1-individual))
    print('shifts, slope, root',*(float(x) for x in (odd,even,new,-alpha/new)))
    for g in (Q(1,1000000), Q(1,1000), Q(1)):
        # Direct connected and remixed reproductive mass, without pooling.
        full = r*(1+g*(184-K))-g*J
        remixed = (1-r)*(1+g*(184-K))-g*(C-J)
        a,c1 = full+remixed/2,remixed/2
        b1 = ((1-z)*remixed+z*(1-g*K))/2
        d = (1-z)*full+b1
        L = 1+g*w
        assert min(a,b1,c1,d)>0 and d < L
        assert a+c1 == 1+g*u and b1+d == 1+g*v
        assert a == A*(1+g*u)+g*odd and b1 == B*(1+g*v)+g*even
        assert (a-L)*(L-d)+b1*c1 == g*(alpha+g*new)
        for t in (Q(0), Q(1,2), Q(1)):
            aa = t*a+(1-t)*A*(a+c1)
            bb = t*b1+(1-t)*B*(b1+d)
            cc,dd = a+c1-aa,b1+d-bb
            assert (aa-L)*(L-dd)+bb*cc == g*(alpha+g*(beta+t*correction))


if __name__ == "__main__":
    test(Q(0))
    test(Q(2,10000000))
