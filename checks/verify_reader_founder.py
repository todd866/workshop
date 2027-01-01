"""Finite fresh encounters and a bound on random replacement of one founder."""
from verify_reader_excursion import Q,ps,qs,den,seed
from verify_switching_reader import optimum

scale = 10**26
edited = seed+8


def empty_flags(m,h,L,steps):
    p,q = Q(ps[m],den),Q(qs[m],den)
    r = 1-1/L
    def row(u):
        co = [(1-u)*(1-r)*scale,(1-u)*r*(1-h),(1-u)*r*h]
        from math import lcm
        d = lcm(*(v.denominator for v in co))
        return tuple(int(v*d) for v in co)+(d,)
    a,b,c,d = row(p)
    e,f,g,j = row(q)
    x = y = scale
    for n in range(1,steps+1):
        x,y = (a+b*x+c*y)//d,(e+f*y+g*x)//j
        yield x,y


def margins(m,h,L,steps):
    for x,y in empty_flags(m,h,L,steps):
        yield x-y


def check(h,L,first_loss):
    # Both coordinates round down by less than one scale unit per step.
    # Each row sum is <= 1, hence each contrast error is at most n units.
    xs = margins(seed,h,L,100000)
    ys = margins(edited,h,L,100000)
    for n,(x,y) in enumerate(zip(xs,ys,strict=True),1):
        assert x > n and y > n
        if n < first_loss:
            assert y-x > 2*n
        else:
            assert x-y > 2*n
        if n in (100,first_loss-1,first_loss,100000):
            print(h,L,n,(y-x)/scale)


def bound(h):
    N = 10**6
    delta = Q(4,10**7)
    assert all(0 < Q(qs[m]-ps[m],den) <= delta for m in (seed,edited))
    s = (delta/(2*h))**2/2
    k = N*s/(1-(N-1)*s)
    error = k*(1-Q(1,N))
    assert error < (Q(13,10**6) if h==Q(1,25) else Q(201,10**6))
    print(h,"relative fixation error below",float(error))


if __name__ == '__main__':
    home,away = Q(1,100),Q(1,25)
    old,new = (optimum(Q(ps[seed],den),Q(qs[seed],den),h)[2] for h in (home,away))
    check(home,old,9312)
    check(away,old,9347)
    check(away,new,100001)
    bound(home)
    bound(away)
