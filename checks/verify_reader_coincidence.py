"""A common stream when no other flags compete, private streams otherwise."""
from verify_reader_consult import Q, p, t, partner, reading
from verify_shared_reader import power, scale


def endpoints(q,k):
    hit = q[1]+q[3]
    idle = 1-hit
    lo,hi = power(idle.numerator,k,idle.denominator)
    return tuple(q[3]+q[1]*Q(w,scale) for w in (lo,hi))


def diff(k):
    a,b = endpoints(p,k)
    c,d = endpoints(t,k)
    return c-b,d-a


def sign(k):
    a,b = diff(k)
    assert a > 0 or b < 0
    return a > 0


def cross(l,r):
    s = sign(l)
    assert sign(r) != s
    while r-l > 1:
        k = (l+r)//2
        if sign(k) == s:
            l = k
        else:
            r = k
    return r



def mixed(q,w):
    shift = w*q[1]
    law = (q[0]+shift,q[1]-shift,q[2]-shift,q[3]+shift)
    assert min(law) >= 0 and sum(law) == 1 and law[1]+law[3] == q[1]+q[3]
    return law


def responses(law0,law1,r,send=2):
    def score(s,b):
        v,cost,listen = reading(Q(1,2),s,b,Q(1,10**8),Q(4,10**13),law0,law1)
        return Q(4,25)*v-cost,Q(3,5)*v-listen
    u,v = score(2,r)
    assert all(score(send,r)[0] > score(s,r)[0] for s in range(4) if s != send)
    if send == 0:
        print("shuffled saving",float(score(0,r)[0]-u))
    assert all(v > score(2,b)[1] for b in range(16) if b != r)


if __name__ == '__main__':
    assert 0 < t[3]-p[3] < partner
    assert p[1] == p[2] > 0 and t[1] == t[2] > 0
    assert cross(0,180000) == 90060
    assert cross(180000,4000000) == 1214455
    for k in (0,90059,90060,180000,1214454,1214455):
        a,b = diff(k)
        assert (a > 0) if k < 90060 or k >= 1214455 else (b < 0)
        print(k,float(a/partner),float(-a*partner/4))
    old = t[3]-p[3]
    responses(p,t,14)
    # All unilateral score differences are affine in the two mixing rates.
    # Check every corner of an enclosing rectangle.
    def bounds(q):
        return [(v-q[3])/q[1] for v in endpoints(q,180000)]
    for x in bounds(p):
        for y in bounds(t):
            responses(mixed(p,x),mixed(t,y),6)
            z = (x+y)/2
            responses(mixed(p,z),mixed(t,z),14,0)
    a,b = diff(180000)
    assert 6016*old < -b and -a < 6017*old
    assert Q(2,10**13) < -b*partner/4 <= -a*partner/4 < Q(21,10**14)
