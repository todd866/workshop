"""Shared environmental trajectories, private draws and fully copied encounters."""
from math import comb, lcm
from verify_reader_founder import Q, seed, edited, ps, qs, den, scale, empty_flags

h,L,n,g = Q(1,25),Q(10130496,1000),100,10


def moments(exact_pair=False):
    # Conditional joint empty probabilities for every subset composition.
    r = 1-1/L
    keys = [(a,b) for a in range(g+1) for b in range(g+1-a)]
    if exact_pair:
        keys = [(0,0),(1,0),(2,0)]
    def row(a,b,law):
        miss = (1-Q(law[seed],den))**a*(1-Q(law[edited],den))**b
        weights = {(i,j): miss*comb(a,i)*comb(b,j)*r**(i+j)*(1-r)**(a+b-i-j)
                   for i in range(a+1) for j in range(b+1)}
        assert sum(weights.values()) == miss
        d = lcm(*(w.denominator for w in weights.values()))
        return [(k,int(d*w)) for k,w in weights.items()],d*h.denominator
    rows = {(k,s):row(*k,law) for k in keys for s,law in enumerate((ps,qs))}
    z = {(k,s):(Q(1) if exact_pair else scale) for k,s in rows}
    for _ in range(n):
        mixed = {(k,s):(h.denominator-h.numerator)*z[k,s]+h.numerator*z[k,1-s]
                 for k,s in rows}
        total = {(k,s):sum(w*mixed[t,s] for t,w in terms)
             for (k,s),(terms,d) in rows.items()}
        z = {k:(v/rows[k][1] if exact_pair else v//rows[k][1]) for k,v in total.items()}
    if exact_pair:
        return z
    for k,m in [((1,0),seed),((0,1),edited)]:
        assert (z[k,0],z[k,1]) == list(empty_flags(m,h,L,n))[-1]
    return z


def changes():
    z = moments()
    def contrast(k):
        v = z[k,0]-z[k,1]
        assert v > n
        return Q(v-n,scale),Q(v+n,scale)
    single = contrast((1,0)),contrast((0,1))
    group = [contrast((g-j,j)) for j in range(g+1)]
    traffic = sum(z[(1,0),s]-z[(0,1),s] for s in (0,1))
    extra = Q(traffic-2*n,2*scale),Q(traffic+2*n,2*scale)
    assert 0 < extra[0] <= extra[1]
    a,b = group[0],single[0]
    assert a[0] > b[1]
    for j,(x,y) in enumerate(zip(group,group[1:])):
        d = y[0]-x[1],y[1]-x[0]
        e = (single[1][0]-b[1],single[1][1]-b[0]) if j == 0 else (Q(0),Q(0))
        assert d[0] > 0 and e[0] >= 0
        # Lower bounds on the two negative endpoint derivatives.
        assert 2*a[0]*d[0] > b[1]*d[1]+a[1]*e[1]
        assert a[0]*e[0]+b[0]*d[0] >= 2*b[1]*e[1]
        def gain(c,i,a=a,b=b,d=d,e=e):
            return ((1-c)*a[i]+c*b[i])*((1-c)*d[i]+c*e[i])/4
        yield gain,extra


def check():
    for j,(gain,extra) in enumerate(changes()):
        def pays(c,fee):
            price = Q(8,10**12)
            if gain(c,0) > price+fee*extra[1]:
                return True
            assert gain(c,1) < price+fee*extra[0]
            return False
        def last(fee):
            lo,hi = 0,10**6
            assert pays(Q(0),fee) and not pays(Q(1),fee)
            while hi-lo > 1:
                mid = (lo+hi)//2
                if pays(Q(mid,10**6),fee):
                    lo = mid
                else:
                    hi = mid
            return lo
        assert gain(Q(0),1)/g < Q(8,10**12)  # one fixed prize
        pair = last(Q(0)),last(Q(1,10**10))
        if j:
            assert all(i < k for i,k in zip(pair,previous))
        previous = pair
        if j in (0,1,9):
            assert pair == {0:(502439,423609),1:(246237,198809),9:(174832,123182)}[j]
        print(j+1,*pair,float(gain(Q(0),0)*10**12))


if __name__ == '__main__':
    check()
