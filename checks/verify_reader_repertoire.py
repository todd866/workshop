"""Previous availability as a cue to current demand, independent task labels."""
from itertools import product
from verify_reader_coincidence import Q, p, t, partner, diff, endpoints, scale
from verify_reader_consult import rate, bit


def bound(k):
    def idle(q):
        return [(b-q[3])/q[1] for b in endpoints(q,k)]
    a,b = diff(k)
    x,y = [(u+v)/2 for u,v in zip(idle(p),idle(t))]
    def out(l,h):
        return Q(l*scale//1,scale),Q(h*scale//1+1,scale)
    return out(a,b),out(x,y)


A,U = bound(60000)
B,V = bound(180000)
fee = Q(5,10**15)
listen = Q(4,10**13)
send = Q(1,10**8)
plain = (0,3,12,15)
# Integer coordinates for all contrasts. The 2 accounts for half visibility.
def contrast(s,r,d,h):
    total = 0
    for i,w in enumerate((h-2*d,d-h,d-h,h)):
        own,other = divmod(i,2)
        msg = 2 if bit(s,other) else other
        total += w*((2-msg)*bit(r,2*own)+msg*bit(r,2*own+1))
    return total


def check(stay,expected):
    premiums = []
    for a,b,u,v in product(A,B,U,V):
        x,y = stay*u+(1-stay)*v,stay*v+(1-stay)*u
        d,h = (x+y)*partner,x*a+y*b
        ds = (d,2*partner-d)
        hs = (h,a+b-h)
        def values(s,r):
            return tuple(contrast(s,r,D,H)*partner/16 for D,H in zip(ds,hs))
        pay = [values(2,r) for r in range(16)]
        def receiver(i,k):
            return Q(3,5)*(pay[i][0]+pay[k][1])-listen*(i not in plain or k not in plain)
        fixed = max(receiver(r,r) for r in range(16))
        assert fixed == receiver(14,14)
        def net(pair):
            i,k = pair
            return receiver(i,k)-fee*(i!=k)
        i,k = expected
        best = net(expected)
        assert all(best > net(pair) for pair in product(range(16),repeat=2) if pair != expected)
        def sender(s):
            return Q(4,25)*(values(s,i)[0]+values(s,k)[1])-send*((1-rate)*bit(s,0)+rate*bit(s,1))
        assert all(sender(2) > sender(s) for s in (0,1,3))
        premiums.append(best-fixed)
    assert all(v > 0 if stay != Q(1,2) else v == 0 for v in premiums)
    print(stay,expected,float(min(premiums)),float(max(premiums)))


def boundaries():
    for a,b,u,v in product(A,B,U,V):
        assert u > v and a > 0 > b and a+b > 0 and a < partner
        idle0 = (v*a+u*b)*partner*Q(3,40)
        slope = (u-v)*(a-b)*partner*Q(3,40)
        total = (a+b)*partner*Q(3,40)
        left,right = (-fee-idle0)/slope,(total+fee-idle0)/slope
        assert Q(303002,10**6) < left < Q(303003,10**6)
        assert Q(807918,10**6) < right < Q(807919,10**6)
        assert 0 < left < Q(1,2) < right < 1


if __name__ == '__main__':
    boundaries()
    check(Q(9,10),(14,6))
    check(Q(1,2),(14,14))
    check(Q(1,10),(6,14))
