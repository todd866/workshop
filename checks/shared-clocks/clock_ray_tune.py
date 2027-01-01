"""Python 3.10+. Run with assertions on alongside clock_ray_gain.py."""
from fractions import Fraction as Q
from math import cos, sin, pi, gamma, sqrt, log1p
from random import Random
from clock_ray_gain import K

P = 7/4
BETA = K*.4*gamma(9/4)/(2*sqrt(pi)*gamma(11/4))
G = .05


def certify():
    # All powers bounded here are nonnegative. Raise to the fourth power.
    def below(y, b):
        assert 0 <= y and 0 <= b and y**3 >= b**4
    for y in [Q(4,25), Q(2,5)]:
        below(y,y+Q(9,100))
    for y in [Q(2,5), Q(3,4)]:
        below(y,y+Q(1,20))
    below(Q(4,25), Q(79,50)*Q(4,25))
    assert 2**7 > (1+Q(7,4)+Q(3,5))**4
    # z=sqrt(3)/2 > .866 at y=.75
    assert Q(866,1000)**2 < Q(3,4)
    assert Q(1,4)**7 < Q(89,1000)**4
    assert Q(3,4)**7 < Q(605,1000)**4
    assert Q(134,1000)**7 < Q(30,1000)**4
    assert 1+10*(1-Q(89+605,1000))-Q(30,1000) > Q(53,10)*Q(3,4)
    y = Q(7,200)
    assert 4*y*(1-y) < Q(3676,10000)**2
    assert (1+Q(3676,10000))**7 < Q(173,100)**4
    assert (1-y)**7 < Q(9396,10000)**4
    assert y**7 < Q(29,10000)**4
    assert 1-Q(9396+29,10000) >= Q(57,1000)
    print("Rational endpoint certificates passed")


def dot(a,b):
    return (a.conjugate()*b).real


def deriv(a,b,d):
    e = (a-b)*abs(a-b)**1.5
    return -1j*(10*a*abs(a)**1.5+e), -1j*((10*abs(b)**1.5+d)*b-e)


def cycle(d,h):
    # Walk from zero receiver share to its first maximum. Reversal of the
    # scalar motion makes the outbound time average the full cycle average.
    a,b = 1+0j,0j
    area = 0.
    for n in range(1,int(10/h)):
        k,l = deriv(a,b,d)
        m,o = deriv(a+h*k/2,b+h*l/2,d)
        p,q = deriv(a+h*m/2,b+h*o/2,d)
        r,t = deriv(a+h*p,b+h*q,d)
        old = abs(b)**2
        a += h*(k+2*m+2*p+r)/6
        b += h*(l+2*o+2*q+t)/6
        y = abs(b)**2
        area += h*(old+y)/2
        assert abs(abs(a)**2+y-1)<1e-8
        assert abs(abs(a-b)**3.5+10*(abs(a)**3.5+abs(b)**3.5)+P*d*y-11)<1e-7
        D = abs(a-b)**2
        rate = 2*dot(b,deriv(a,b,d)[1])
        assert abs(rate**2-D**1.5*(4*y*(1-y)-(D-1)**2))<1e-7
        if rate<=0:
            return y, area/(n*h), n*h
    raise AssertionError("turn not reached")


def impulses(d,until,amp,seed):
    # Leading kick model in the reference frame of the first pair.
    # Geometric skips. Replace summed i.i.d. normalised gaps by their means.
    rng = Random(seed)
    a,b = 1+0j,0j
    ds = G*BETA*amp**1.5
    end = int(until/ds)
    n,active = 0,0
    while True:
        skip = 1+int(log1p(-rng.random())/log1p(-3*amp))
        n += skip
        if n>end:
            break
        b *= complex(cos(d*ds*skip),-sin(d*ds*skip))
        swap = rng.getrandbits(1)
        x,y = (b,a) if swap else (a,b)
        angle = rng.random()*2*pi
        v = complex(cos(angle),sin(angle))
        h = 3*rng.random()
        u,w = dot(x,v)-h,dot(x-y,v)-h
        if max(u,w)<=0:
            continue
        active += 1
        scale = -1j*v*K*sqrt(amp)
        edge = scale*G*max(0,w)**1.5
        x += edge+scale*max(0,u)**1.5
        y -= edge
        a,b = (y,x) if swap else (x,y)
        assert abs(a)**2+abs(b)**2<1.4**2
    return end, active, abs(b)**2/(abs(a)**2+abs(b)**2)


def main():
    certify()
    for d in [0,2.75,2.875,3]:
        shares = []
        for delta in (d,-d) if d else (0,):
            peak,mean,time = cycle(delta,.0001)
            coarse = cycle(delta,.0002)
            assert max(abs(x-y) for x,y in zip((peak,mean,time),coarse))<.0003
            print(f"offset {delta:+.3f}, peak {peak:.7f}, mean {mean:.6f}, time {time:.5f}")
            if delta>0:
                assert peak>.75 and mean>.06
            elif delta<0:
                assert peak<.035
            else:
                assert peak<.064
            shares.append(mean)
            if abs(delta)==2.875:
                for seed in (15,29):
                    n,k,f = impulses(delta,time,.001,seed)
                    print(f"  seed {seed}, {n} trials, {k} contacts, receiver {f:.6f}")
                    assert abs(f-peak)<.1
        if d:
            high = .51*shares[0]+.49*(1-shares[1])
            assert high>.50345
            print(f"faster pair mean share from 49% starting share {high:.6f}")


if __name__=="__main__":
    main()
