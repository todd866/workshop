"""Independent real-space crossings and frequency-domain energy checks.
Run python3 -B clock_ray.py. Only the Python standard library is required.
"""
from fractions import Fraction as F
from math import cos, pi, sin, sqrt


def returns(x):
    if x <= 1:
        return 0
    return (1-1/x**2)*(2+1/(x*(3+x)))/8


def exact():
    def bounds(lo, hi):
        a = (1-1/lo**2)*(2+1/(hi*(3+hi)))/8
        b = (1-1/hi**2)*(2+1/(lo*(3+lo)))/8
        return a, b

    a, _ = bounds(F(11, 10), F(11, 10))
    assert F(36, 100)**2 < F(13, 100) < F(37, 100)**2
    d, e = bounds(F(136, 100), F(137, 100))
    for b in (d, e):
        for j in range(101):
            p = F(j, 100)
            for k in range(101):
                r = F(k, 100)
                m = 2*p*(1-p)*(1-r)
                h = p*p+r*p*(1-p)
                c = F(6, 100)
                between = m*(F(1, 2)-p)*(a-c/2)+h*(1-p)*(b-c)
                within = -m*c/4
                gap = (1-r)*(a+p*(b-2*a))+r*b-c
                assert between+within == p*(1-p)*gap
                if k == 50:
                    assert gap > F(24, 1000)
                if j == 10 and k == 0:
                    assert gap < -F(6, 1000)
    print('20,402 rational selection checks')


def integrate(fun, cuts, panels):
    total = 0.
    for a, b in zip(cuts, cuts[1:]):
        h = (b-a)/panels
        total += h/3 * (fun(a)+fun(b)+sum(
            (4 if j % 2 else 2)*fun(a+j*h) for j in range(1, panels)))
    return total


def work(g, eps, panels, sender=None, receiver=1):
    # Two independent scalar responses after diagonalising the spring matrix.
    h = sqrt(.04+g*g)
    lo, hi = .7+g-h, .7+g+h
    s = sqrt((1-.2/h)/2)
    c = sqrt((1+.2/h)/2)

    def density(w, m):
        def den(lam):
            return 3+lam-w*w-m+1j*eps*w

        if sender is None:
            # Average over the unit-energy sphere, then split the output equally.
            value = sum((w*w+abs(3+l-m)**2/(3+l))/abs(den(l))**2
                        for l in (lo, hi))/4
        else:
            # For the right load, add amplitudes BEFORE squaring.
            z = s*(c*sender+s*receiver)/den(lo)+c*(-s*sender+c*receiver)/den(hi)
            value = w*w*abs(z)**2
        return eps*value/pi

    def below(t):
        w = sin(t)
        z = 3-w*w
        return cos(t)*density(w, 2/(z+sqrt(max(0., z*z-4))))

    def band(t):
        w = sqrt(3-2*cos(t))
        return sin(t)/w*density(w, complex(cos(t), -sin(t)))

    def above(t):
        if t == 1:
            return eps/pi*(.5 if sender is None else receiver**2)
        x = t/(1-t)
        w = sqrt(5+x*x)
        m = -2/(2+x*x+x*sqrt(4+x*x))
        return x/w/(1-t)**2*density(w, m)

    cuts = [0., 1.]
    if hi > 1:
        peak = (hi-1)/sqrt(hi)
        t = peak/(1+peak)
        cuts.append(t)
        h = eps/4
        while h < 1:
            cuts.extend(y for y in (t-h, t+h) if 0 < y < 1)
            h *= 2
    return (integrate(below, [0, pi/2], panels)+integrate(band, [0, pi], panels)
            + integrate(above, sorted(cuts), panels))


def steady():
    limits = [0., returns(1.1), returns(1+sqrt(.13))]
    prices = [189/24200, 1701/24200, 4725/24200]
    print('epsilon, per-founder shares 0/1/2 springs, right work for +2/0/-2')
    for e in (.01, .001, .0001, .00001):
        def grid(k):
            return ([work(g, e, k) for g in (0, .15, .3)]
                    + [work(.15, e, k, v) for v in (2, 0, -2)])
        coarse, fine = grid(512), grid(1024)
        error = max(abs(a-b) for a, b in zip(coarse, fine))
        assert error < 2e-7, (e, error)
        print(e, *(round(v, 8) for v in fine))
        assert abs(work(.15, e, 64, 2, 0)-work(.15, e, 64, -2, 0)) < 1e-12
        assert abs(work(0, e, 64, 2)-work(0, e, 64, -2)) < 1e-12
    assert max(abs(a-b) for a, b in zip(fine, limits+prices)) < .00015
    print('limits', *(round(v, 8) for v in limits+prices))


def crossings(g, length):
    # Truncate each ray. Integrate the coupled physical sites directly by a
    # Taylor step, using its local polynomial to locate the zeros inside it.
    dt = .4
    q = [.7, -.3]+[0.]*(2*length-2)
    v = [-.6, .9]+[0.]*(2*length-2)
    hits = [[], []]

    def advance(q, v):
        a, b = q, v
        x, y = q[:], v[:]
        polys = [[q[0]], [q[1]]]
        for k in range(1, 23):
            h = dt/k
            z = [(-3*u+l+r)*h for u, l, r in zip(a, [0., 0.]+a, a[2:]+[0., 0.])]
            z[0] += h*(g*(a[1]-a[0])-.5*a[0])
            z[1] += h*(g*(a[0]-a[1])-.9*a[1])
            a, b = [h*t for t in b], z
            x = [u+w for u, w in zip(x, a)]
            y = [u+w for u, w in zip(y, b)]
            for i in range(2):
                polys[i].append(a[i])
        return x, y, polys

    for j in range(500):
        x, y, polys = advance(q, v)
        for i in range(2):
            if q[i]*x[i] >= 0:
                continue
            l, r = 0., 1.
            for _ in range(40):
                t = (l+r)/2
                val = 0.
                for coef in reversed(polys[i]):
                    val = val*t+coef
                if val*q[i] > 0:
                    l = t
                else:
                    r = t
            hits[i].append((j+t)*dt)
        q, v = x, y
    return hits


def compare():
    for g in (.15, .3):
        a, b = crossings(g, 220)
        c, d = crossings(g, 280)
        assert len(a) == len(c) and len(b) == len(d)
        assert max(abs(x-y) for x, y in zip(a+b, c+d)) < 1e-9
        lam = .7+g+sqrt(.04+g*g)
        spacing = pi/sqrt(3+lam+1/lam)
        tail = [x for x in a if 150 < x < 198]
        gap = max(min(abs(x-y) for y in b) for x in tail)
        err = max(abs(x-y-spacing) for x, y in zip(tail[1:], tail))
        print('spring', g, 'late gaps', gap, 'spacing error', err, 'ticks', len(tail))
        assert len(tail) >= 30 and gap < .1 and err < .1


if __name__ == '__main__':
    exact()
    steady()
    compare()
