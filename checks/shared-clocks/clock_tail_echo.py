"""Rational four-event and three-event reconstruction, with interval controls."""
from fractions import Fraction as F
from itertools import product
from math import isqrt, isclose, log, log1p, pi, exp, sqrt, sin


def root(z):
    r = F(isqrt(z.numerator), isqrt(z.denominator))
    assert r*r == z
    return r


def gap(t):
    return (t+1)**3-t**3


def zs(b, d, x, n):
    return [b+d*(x+i)**3 for i in range(n)]


def products(z):
    return z[0]*z[2], z[0]*z[3], z[1]*z[3]


def inverse4(p, q, r):
    # Reverse the path if needed. Returned x,b,d use increasing Z.
    if p > r:
        p, r = r, p
    assert 0 < p < q < r
    c, g = r/(r-q), p/(q-p)
    a, h, k = 3*(c+1-g), 3*c+9-15*g, c+7-19*g
    disc = root(h*h-4*a*k)
    xs = {(-h+j*disc)/(2*a) for j in (-1, 1)}
    x, = [x for x in xs if x > 0 or x < -3]
    u = (c-1)*gap(x)
    d = root(p/(u*(u+gap(x)+gap(x+1))))
    b = d*(u-x**3)
    assert products(zs(b, d, x, 4)) == (p, q, r)
    return x, b, d


def inverse3(lens, p):
    x = root(1+p/(lens[0]*lens[2]))-1
    ans = set()
    for ls in (lens, lens[::-1]):
        z = [(x+i)*t for i, t in enumerate(ls)]
        d = (z[1]-z[0])/gap(x)
        b = z[0]-d*x**3
        if zs(b, d, x, 3) == z:
            ans.add((x, b, d))
    assert len(ans) == 1
    return ans.pop()


def duration(b, d, x, k):
    return abs(float(d*((x+k)**3-x**3)/3)+float(b)*log1p(float(k/x)))


def integrate(b, d, x, k):
    # Integrate the scale factor directly along the comoving worldline.
    n = 2048
    t, p, q = float(x), float(b), float(d)
    def a(i):
        y = t+i*k/n
        return (p+q*y**3)/abs(y)
    return k/(3*n)*(a(0)+a(n)+sum((2+2*(i % 2))*a(i) for i in range(1, n)))


def checks():
    n4 = n3 = ntime = 0
    for t, d, b in product([F(i, 3) for i in range(1, 17)],
                            [F(i, 7) for i in (-7, -2, 0, 1, 4, 7)],
                            list(map(F, (-2, 0, 1, 7, 90, 700)))):
        z = zs(b, d, t, 4)
        if min(z) <= 0:
            continue
        lens = [z[i]/(t+i) for i in range(3)]
        for ls in (lens, lens[::-1]):
            assert inverse3(ls, z[0]*z[2]) == (t, b, d)
            n3 += 1
        if d:
            for w in (z, z[::-1]):
                x0 = t if d > 0 else -3-t
                assert inverse4(*products(w)) == (x0, b, abs(d))
                n4 += 1
        assert isclose(duration(b, d, t, 3), integrate(b, d, t, 3),
                       rel_tol=3e-10, abs_tol=1e-9)
        ntime += 1
    print(f"{n4} exact tail inversions, {n3} exact calibrated-front inversions")
    print(f"{ntime} independent proper-time quadratures")
    for b, d, t in ((0, 1, 1), (F(81,52), F(23,52), 1), (45,-1, F(1,2))):
        b, d, t = map(F, (b, d, t))
        pqr = products(zs(b, d, t, 4))
        x, b1, d1 = inverse4(*pqr)
        print("products", *map(str, pqr), "-> x,b,d", *map(str, (x, b1, d1)),
              "duration", f"{duration(b1,d1,x,3):.9f}")
    # A path reversal is ambiguous only for equal end lengths.
    assert inverse3([F(1), F(10,13), F(1)], F(3)) == (F(1),F(12,13),F(1,13))
    print("equal-end ambiguity checked")
    # A fifth unordered event supplies a consistency test absent in a free product graph.
    z = zs(F(2), F(3), F(1), 5)
    edges = {(i,j): z[i]*z[j] for i in range(5) for j in range(i+2,5)}
    assert root(edges[0,2]*edges[0,4]/edges[2,4]) == z[0]
    print("near de Sitter: relative product difference and proper-time difference")
    for d in (F(1,100),F(1,10**6),F(1,10**12),F(0)):
        p, q = [products(zs(F(1),d,F(t),4)) for t in (1,3)]
        error = max(abs(1-a/b) for a,b in zip(p,q))
        dt = duration(F(1),d,F(1),3)-duration(F(1),d,F(3),3)
        print(f"{float(d):.1e} {float(error):.3e} {dt:.9f}")
    assert isclose(dt,log(2))


def carrier():
    # Differentiate the complex clock wave in its ORIGINAL field equation
    # without fitting its phase. a=A*r^2+B/r, r on the positive branch.
    for w in (1, 2, 4, 13):
        xi = (w*w+9/4)/12
        k = .5+1j*w
        for A, B in ((1, 0), (0, 3), (1, 2), (2, -1)):
            for r in (1., 2., 5., 17.):
                a = A*r*r+B/r
                da = 2*A*r-B/r**2
                dda = 2*A+2*B/r**3
                field = r**k/a
                z = k/r-da/a
                first = z*field
                second = (z*z-k/r**2-dda/a+(da/a)**2)*field
                terms = second, 2*da/a*first, 6*xi*dda/a*field
                assert abs(sum(terms)) < 1e-12*sum(map(abs, terms))
        # Two arcs each of length 3π/4, separated by π/4, sin^4 bumps.
        width = 3*pi/4
        height = sqrt(4*pi)*w*8/(3*width)
        for offset in (0, pi):
            for j in (0, 1, 3):
                bins = 256
                dy = width/(bins*w)
                integral = 0
                for i in range(bins):
                    y = (2*j*pi+offset)/w+(i+.5)*dy
                    angle = (w*y-offset) % (2*pi)
                    integral += height*sin(pi*angle/width)**4*dy
                assert isclose(integral/sqrt(4*pi),1,rel_tol=2e-12)
    print("64 carrier equation residuals and 24 gate integrals passed")
    print("w=4: dust time ratio per turn, amplitude ratio",
          f"{exp(6*pi/4):.6f}", f"{exp(-3*pi/4):.6f}")


if __name__ == "__main__":
    checks()
    carrier()
