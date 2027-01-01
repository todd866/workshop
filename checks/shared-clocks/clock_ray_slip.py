"""Exact reproduction and load checks, plus independent numerical rotor tests."""
from fractions import Fraction as Q
from itertools import product
from math import pi, sin, cos, sqrt, isqrt

F, S = Q(8, 9), Q(24, 25)
B, G = Q(7, 18), Q(27, 50)


def supply(y):
    # Rational quarter circle, followed by a branch testing surplus capacity.
    if y <= 1:
        x, r = 2*y/(1+y*y), (1-y*y)/(1+y*y)
        assert x*x + r*r == 1
    else:
        x, r = y, Q(0)
    # Use first and second moments of the two speeds, independently of the score.
    fast = (1 + 2*r/3 + r/9)/2
    slow = 3*(1 - 2*r/5 + r/25)/2
    assert fast == F - B*(1-r) and slow == S + G*(1-r)
    return x, fast, slow


def census(y, a, c, p):
    x, f, s = supply(y)
    f -= c*x
    assert min(f, s) > 0
    total = tagged = within = between = Q(0)
    for i, j in product((0, 1), repeat=2):
        pi_i, pi_j = (p if i else 1-p), (p if j else 1-p)
        w = pi_i*((1-a)*pi_j + a*(i == j))
        u, v = (f, s) if i else (F, S)
        total += w*(u+v)
        tagged += w*(u*i+v*j)
        within += w*(i-j)*(u-v)/4
        between += w*(Q(i+j, 2)-p)*(u+v)/2
    assert tagged-p*total == 2*(within+between)
    assert tagged-p*total == p*(1-p)*(f-F+a*(s-S))
    if y > 0 and a < 1:
        assert within < 0
    if y == 1 and c == Q(1, 10):
        assert (tagged > p*total) == (a > Q(220, 243))
        assert (tagged == p*total) == (a == Q(220, 243))
    if a == 1 and c == Q(1, 10) and 0 < x <= 1:
        assert (tagged > p*total) == (x > Q(6120, 6649))
        assert (tagged == p*total) == (x == Q(6120, 6649))
    return f-F+a*(s-S)


def direct():
    trials = 0
    ys = {Q(j, 32) for j in range(65)} | {Q(45, 68)}
    for a, c, p in product([Q(i, 10) for i in range(11)] + [Q(220, 243)],
                           [Q(1, 20), Q(1, 10), Q(34, 225), Q(1, 5)],
                           [Q(1, 100), Q(1, 3), Q(1, 2), Q(99, 100)]):
        scores = {y: census(y, a, c, p) for y in ys}
        best = {y for y in ys if scores[y] == max(scores.values())}
        expected = {int(a*G > B+c)} if a*G != B+c else {0, 1}
        assert best == expected
        trials += len(ys)
    print("exact two-type censuses", trials)


def many():
    # Independent marginalisation over all ordered pairs in a mixed population.
    states = [Q(0), Q(1, 4), Q(45, 68), Q(1), Q(5, 4), Q(2)]
    freq = [Q(j, 21) for j in range(1, 7)]
    tests = 0
    for a in (Q(0), Q(4, 5), Q(220, 243), Q(1)):
        rates = [Q(0)]*len(states)
        for i, j in product(range(len(states)), repeat=2):
            x, f, s = supply(states[i])
            w = freq[i]*(a*(i == j)+(1-a)*freq[j])
            rates[i] += w*(f-x/10)/2
            rates[j] += w*s/2
        scores = [census(y, a, Q(1, 10), Q(1, 2)) for y in states]
        for i, j in product(range(len(states)), repeat=2):
            assert rates[i]/freq[i]-rates[j]/freq[j] == (scores[i]-scores[j])/2
            tests += 1
    print("exact many-type comparisons", tests)


def rotor():
    # Midpoint quadrature with the raw port speeds as functions of relative angle.
    m = 32768
    for x in (0, 0.2, 0.71, 0.95, 0.999, 0.99999):
        duration = f = s = 0.
        for j in range(m):
            torque = x*sin(2*pi*(j+0.5)/m)/2
            vf, vs = (2-torque)/1.5, (2+torque)/2.5
            dt = (2*pi/m)/(vf-vs)
            duration += dt
            f += 0.5*vf**2*dt
            s += 1.5*vs**2*dt
        r = sqrt(1-x*x)
        assert abs(duration*r*8/(15*2*pi)-1) < 1e-9
        assert abs(f/duration-(0.5+float(B)*r)) < 1e-9
        assert abs(s/duration-(1.5-float(G)*r)) < 1e-9
    print("numerical slip integrals", 6)
    # Integrate from several angles, including past the marginal fixed point.
    tests = 0
    for x, initial in product((1, 1.01, 1.4, 2), (-2., 0., 1.6, 2., 4.)):
        t, dt = initial, 0.05

        def rate(u):
            return (2-x*sin(u)/2)/1.5-(2+x*sin(u)/2)/2.5

        for _ in range(32000):
            k = rate(t)
            l = rate(t+dt*k/2)
            b = rate(t+dt*l/2)
            t += dt*(k+2*l+2*b+rate(t+dt*b))/6
        assert abs(rate(t)) < 1e-5 and abs(t-initial) <= 2*pi + 1e-9
        assert abs(x*sin(t)-1) < 2e-5 and cos(t) > -1e-6
        tests += 1
    print("numerical capture trajectories", tests)


def varied_supply():
    # Exact outward enclosures via integer square roots on a 1/200 grid.
    scale = 10**12

    def d_interval(i, j):
        u = max(0, j*j-i*i)*scale**2
        root = isqrt(u)
        upper = root + (root*root != u)
        return (Q(j*(j*scale-upper), 40000*scale),
                Q(j*(j*scale-root), 40000*scale))

    count = 0
    for p in [Q(j, 32) for j in range(33)] + [Q(3, 17)]:
        bounds = []
        for i in range(401):
            pair = zip(d_interval(i, 200), d_interval(i, 250))
            bounds.append(tuple((G-B)*((1-p)*l+p*h)-Q(i, 2000) for l, h in pair))
        winners = {200} if p < Q(3, 17) else {250} if p > Q(3, 17) else {200, 250}
        value = max(l for l, h in bounds)
        assert value > 0
        assert all((l == h == value if i in winners else h < value)
                   for i, (l, h) in enumerate(bounds))
        count += len(bounds)
    print("certified two-supply comparisons", count)

    h = float(G-B)
    b = 1.25
    m = 0.025/h
    x = sqrt((b*b+sqrt(b**4-4*m*m))/2)
    assert 1 < x < b
    assert abs(4*h*x*sqrt(b*b-x*x)-0.1) < 1e-12

    def objective(y):
        return h*((b**3-1)-(max(0, b*b-y*y)**1.5-max(0, 1-y*y)**1.5))/0.75-y/10

    assert all(objective(x) > objective(i/2000) for i in range(4001))
    n = 65536
    for y in (0.4, 1., 1.22, x, b, 1.6):
        terms = (1+(i+0.5)/(4*n) for i in range(n))
        raw = sum(a*a-a*sqrt(max(0, a*a-y*y)) for a in terms)/n
        assert abs(h*raw-y/10-objective(y)) < 1e-8
    print("uniform supply optimum, capture fraction, advantage", x, 4*(x-1), objective(x))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions required")
    direct()
    many()
    rotor()
    varied_supply()
