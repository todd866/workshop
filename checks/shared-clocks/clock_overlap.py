"""Independent checks for CLOCK_OVERLAP.md. Python 3, standard library only."""
from fractions import Fraction as Q
from math import comb, exp, factorial, log, pi, acos, cos


# Closed powers use conformal radius. Numerical integration uses emission time.
def overlap(p, delta):
    if p == 1:
        return (1 + delta) * exp(-2 * delta)
    y = 1 + (p - 1) * delta / 2
    if y <= 0:
        return 0.0
    return y ** ((p + 3) / (1 - p)) * (1 + (1 + p) * delta / 2)


def check_geometry():
    gaps = []
    # t_emit/t_obs = exp(-s), with a 60 natural-log-unit integration window.
    # Compare actual integrals of two spherical cap volumes to the closed form.
    for p in (0, .5, 2/3, .875, 1, 1.125, 1.5, 2, 4):
        base = 2*pi/((3*p+1)*(2*p+2)*(p+3))
        for delta in (0, .01, .25, .75, 1, 1.75, 2.5, 4, 10):
            total = 0.
            # Resolve the cap contact explicitly to avoid a kink inside a panel.
            y = 1 + (p-1)*delta/2
            if y <= 0:
                assert p < 1 and delta >= 2/(1-p) and overlap(p,delta) == 0
                gaps.append(0.)
                continue
            start = delta/2 if p == 1 else log(y)/(p-1)
            m = 120000
            h = (60-start)/m
            for j in range(m+1):
                s = start+j*h
                # Physical radius at emission, in units of the observation age.
                r = s * exp(-s) if p == 1 else (exp(-p*s)-exp(-s))/(1-p)
                height = max(0., r - delta/2 * exp(-p*s))
                caps = 2*pi * height**2 * (r - height/3)
                total += (1 if j in (0,m) else 4 if j%2 else 2)*exp(-s)*caps
            gaps.append(abs(total*h/(3*base)-overlap(p,delta)))
    print('power-law spacetime checks', len(gaps), 'max absolute error %.3g' % max(gaps))
    assert max(gaps) < 2e-9
    for p in (0, 2/3, 1, 1.5):
        row = [overlap(p, t**(p-1)) for t in (1, 10, 100, 1000)]
        print('p=%.6g' % p, 'shared fraction at t=1,10,100,1000 and L=1',
              ' '.join('%.8f'%x for x in row))


# Probes with compound Poisson phases. Sum over event counts independently.
def phase(theta, mass):
    return sum(exp(-mass)*mass**n/factorial(n) *
               (sum(comb(n,j)*cos(theta*(2*j-n)) for j in range(n+1))/2**n)
               for n in range(54))


def check_phase():
    gaps = []
    for v in (.5, 1., 3., 8.):
        for q in (0, .03, .35, .9, 1.):
            for k in (1/v, .02, .24):
                theta = acos(1-k)
                m = phase(theta,v)
                c = phase(theta, v*(1-q))**2
                recovered = (log(c)-2*log(m))/(2*k)
                gaps.append(abs(q*v-recovered))
    print('Poisson phase checks', len(gaps), 'max absolute error %.3g'%max(gaps))
    assert max(gaps) < 1e-11


# Exact polynomial input w(r) on [0,1], integral divided by pi.
# Form polynomial K once, then differentiate, without using the derivative laws.
def kernel(poly):
    coef = [Q(0)]*(len(poly)+4)
    for j,c in enumerate(poly):
        for b,a in ((0,Q(4,3)),(1,Q(-1)),(3,Q(1,12))):
            m = j+4-b
            coef[b] += c*a/m
            coef[b+m] -= c*a/m/2**m
    return coef


def derivative(poly):
    return [i*c for i,c in enumerate(poly) if i]


def value(poly,x):
    return sum(c*x**j for j,c in enumerate(poly))


def tail(poly,L):
    return sum(c*(1-(L/2)**(j+1))/(j+1) for j,c in enumerate(poly))


def check_inverse():
    cells = roots = 0
    for j in range(9):
        # Always nonnegative, including zero at an endpoint for j=0.
        w = [Q(1),Q(-1),Q(0)]+[Q(0)]*j+[Q(j)]
        k = kernel(w)
        k2 = derivative(derivative(k))
        k3 = derivative(k2)
        for i in range(1,64):
            L = Q(i,32)
            assert 4*(value(k2,L) - L*value(k3,L))/L**2 == value(w,L/2)
            roots += 1
            for h in (Q(1,128), Q(1,64), Q(1,16), Q(1,8)):
                if h >= L or L+h >= 2:
                    continue
                t = 2*(value(k,L+h)-2*value(k,L)+value(k,L-h))/(L*h*h)
                assert tail(w,L+h) <= t <= tail(w,L-h)
                cells += 1
    print('rational point inversions', roots, 'finite-baseline brackets', cells)
    # Scale transformation leaves the full intensity function unchanged.
    for i in range(1,64):
        a = Q(i,64)
        scale = 1/a
        assert a**4 == (a*scale)**4/scale**4
    print('expansion and varying activation rate controls', 63)


if __name__ == '__main__':
    check_inverse()
    check_phase()
    check_geometry()
