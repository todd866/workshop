"""Contest proceeds and local reports share the same two exchanges."""
from verify_echo_report_window import Q, weights, r, p, eta, m
from itertools import product


def certificate(a):
    # Largest absolute conditional mean transfer over all matched types.
    eps = a*max(abs(m[i][j]-m[j][i]) for i,j in product(range(4), repeat=2))/(2**44+900000000)
    h, H = 1-eps, 1+eps
    def high(k):
        u,v,w = weights(k,H)
        extra = v*a*a/(H*H)
        assert extra < 1
        return (u*k+v*k*k/4)/(1-extra)

    fixed = max(high(k) for k in range(2,100,2))
    u,v,w = weights(6,h)
    loss = v*a*a/(2*h*h)
    u -= loss/(1-Q(94,100)*h)
    assert u > 0 and u*(1-Q(94,100)*h) == v*3*Q(94,100)*h-loss
    cap = eta/(1-Q(98,100)*H)
    base = 6*u+9*v-(200*u+10000*v+cap*(w-v))/20000
    A = 4*w*(1-r)/100
    B = 4*(u+2*v-2*min(0,u-46*v))
    decay = p*Q(98,100)*(1+a)
    old = p*decay**9
    new = p*eta*(1-decay**9)/(1-decay)
    denom = 1-A*h+A*(1+a)*old+B*10*(1-p)
    assert denom > 0
    if a == Q(3,10):
        assert fixed < Q(4248,10**6) and base > Q(1528,10**6)
        assert A*h > Q(6664,10000) and A*(1+a) < Q(867,1000)
        assert 0 < 10*B*(1-p) < Q(617,100000)
        assert decay < Q(517,1000) and p < Q(406,1000) and p*eta < Q(43,10**6)
    return (base-A*(1+a)*new)/denom, fixed


def pairs():
    # Two independent fair transfers at maximum magnitude. Test both
    # covariance signs and every placement of four two-bit types.
    a = Q(3,10)
    for types in product(range(4), repeat=4):
        X,Y = [[(t>>j)&1 for t in types] for j in range(2)]
        D = types.count(3)
        def total(bits, moves):
            return sum(bits)+sum(t*(bits[2*i]-bits[2*i+1]) for i,t in enumerate(moves))
        cov = sum(total(X,z)*total(Y,z) for z in product((-a,a),repeat=2))/4-sum(X)*sum(Y)
        assert -a*a*(sum(X)+sum(Y))/2 <= cov <= a*a*D


if __name__ == "__main__":
    pairs()
    for i in (0,3,4):
        low, high = certificate(Q(i,10))
        assert (low > high) == (i != 4)
        print(i/10, float(low), float(high))
