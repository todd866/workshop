"""Run with Python 3.10+ and assertions enabled. No data or packages required."""
from fractions import Fraction as Q
from math import cos, sin, pi, sqrt, hypot, fsum
from cmath import exp


def response(d):
    return 2*d / ((d+1j)*(3+4*d+2j*d))


def exact():
    delta = Q(24, 500)
    assert Q(72, 685)-delta*(2-delta)/(2*(1-delta)**2) > Q(53, 1000)
    for j in range(1, 1001):
        d = Q(j, 100)
        a, b = d*(1+4*d), 3+4*d+2*d*d
        x, y = 2*a/(a*a+b*b), -2*b/(a*a+b*b)
        u, v = ((1+2*d)*x-d*y)/2, ((1+2*d)*y+d*x)/2
        assert 2*d*u-v-(1+d)*y == 1 and 2*d*v+u+(1+d)*x == 0
        assert d*x > 0


def prediction(w):
    # Orthonormal eigenvectors of the path Laplacian, excluding the constant.
    n = len(w)
    weights = []
    z = 0j
    for j in range(1, n):
        a = pi*j/n
        c = sqrt(2/n)*fsum(v*cos(a*(i+0.5)) for i, v in enumerate(w))
        weights.append(c*c)
        z += c*c*response(2-2*cos(a))
    assert abs(sum(weights)-1) < 1e-13
    return z


def path(w, eps, k, step):
    # Integrate in site coordinates. The last variable accumulates radiated work.
    n = len(w)
    # Allow the slowest transverse mode at least 24 decay times.
    stop = max(96, round(24/(1-cos(pi/n)))+1)
    def rhs(z):
        x, v = z[:n], z[n:2*n]
        u = x.copy()
        for i in range(n-1):
            q = k*(x[i]-x[i+1])**2
            u[i] += q
            u[i+1] += q
        a = [-s for s in u]
        loss = 0.
        for i in range(n-1):
            dv = v[i]-v[i+1]
            force = (1+2*k*(u[i]+u[i+1]))*(x[i]-x[i+1])+dv
            a[i] -= force
            a[i+1] += force
            loss += dv*dv
        return v + a + [loss]

    def shifted(z, s, f):
        return [p+s*q for p, q in zip(z, f)]

    z = [0.]*n + [eps*r for r in w] + [0.]
    for _ in range(round(stop/step)):
        a = rhs(z)
        b = rhs(shifted(z, step/2, a))
        c = rhs(shifted(z, step/2, b))
        d = rhs(shifted(z, step, c))
        z = [p+step*(q+2*r+2*s+t)/6 for p, q, r, s, t in zip(z, a, b, c, d)]
    x, v = z[:n], z[n:2*n]
    u = x.copy()
    energy = fsum(p*p/2 for p in v)
    for i in range(n-1):
        a = (x[i]-x[i+1])**2
        energy += a/2
        u[i] += k*a
        u[i+1] += k*a
    energy += fsum(p*p/2 for p in u)
    assert abs((energy+z[-1])/(eps*eps/2)-1) < 2e-7
    assert max(hypot(a-fsum(x)/n,b-fsum(v)/n) for a,b in zip(x,v)) < 2e-9*eps
    # (m' + i m) exp(-it) is the demodulated common motion.
    return -(fsum(v)+1j*fsum(x))*exp(-1j*stop)/(2*eps*eps)


def main():
    exact()
    for raw in ([1,-1], [1,2,-3], [2,-1,3,-4,0], [2,-1,3,-4,0,1,-1]):
        length = sqrt(sum(x*x for x in raw))
        w = [x/length for x in raw]
        ref = prediction(w)
        z = path(w, .002, 1, .01)
        refined = path(w, .002, 1, .005)
        smaller = path(w, .001, 1, .005)
        flipped = path(w, .002, -1, .01)
        control = path(w, .002, 0, .01)
        assert abs(control) < 1e-9
        assert abs(z-refined) < 1e-7 and z.real > 0 > flipped.real
        assert abs(smaller-ref) < abs(refined-ref) < .003
        if len(w) == 2:
            assert refined.real > .053 and abs(refined-ref) < .00001
        print(f"n={len(w)}  leading={ref:.8f}  scaled={refined:.8f}  "
              f"ratio={abs(refined-ref)/abs(smaller-ref):.3f}  control={abs(control):.2g}")
    print("1000 rational modal identities and 20 site integrations passed")


if __name__ == "__main__":
    main()
