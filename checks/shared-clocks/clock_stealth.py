"""Independent checks for CLOCK_STEALTH. Python 3, no third-party packages."""
from fractions import Fraction as F
from math import log, sqrt
from cmath import exp


def stress():
    # Direct differentiation of each real field in conformal time.
    # Unit comoving box. Each basis vector is multiplied by exp(i*y*w).
    checked = 0
    for A, B, t in [(1, 0, 3), (0, -2, -2), (2, 3, 2), (2, 1, -3),
                     (1, 2, 1), (2, -1, 1)]:
        a = A*t*t+B/t
        ap, app = 2*A*t-B/t**2, 2*A+2*B/t**3
        h = ap/a
        u = h*t
        for w in (0.5, 1., 2., 4.):
            xi = (w*w+9/4)/12
            for amp in (0j, 1j, .25+.6j):
                k = .5+1j*w
                v = exp(1j*w*log(abs(t)))
                f = sqrt(abs(t))*v/a
                fp = f*(k/t-h)
                fpp = f*((k/t-h)**2-k/t**2-app/a+h*h)
                def pair(z):
                    return (z.real, (amp*z).real)
                def dot(x, y):
                    return sum(i*j for i, j in zip(x, y))
                phi, dp, ddp = map(pair, (f, fp, fpp))
                X, K = dot(phi, phi), dot(dp, dp)
                dX, ddX = 2*dot(phi, dp), 2*(K+dot(phi, ddp))
                rho = (K/2+xi*(3*h*h*X+3*h*dX))/a**2
                pressure = (K/2-xi*((2*app/a-h*h)*X+ddX+h*dX))/a**2
                q, p = pair(v), pair(1j*w*v)
                g = 9*A*B*t/a**2
                c = 3*xi-.5
                D = dot(p, q)
                diff = (dot(p, p)-w*w*dot(q, q))/2
                e = diff+(.5+2*c*u)*D+c*g*dot(q, q)
                assert abs(rho*a**4*abs(t)-e) < 2e-11
                assert abs(pressure*a**4*abs(t)-e+4*xi*(diff+D/2)) < 2e-11
                if amp == 1j:
                    assert abs(rho*a**6-9*c*A*B*(1 if t > 0 else -1)) < 2e-10
                    assert abs(rho-pressure) < 1e-11
                checked += 1
    print(checked, "direct classical stress checks including a stationary scale factor point")


def tensor():
    # Local Taylor series of the squared tensor pump a²F at τ=1, with
    # M²=1, ξC²=f. The de Sitter normalization uses a=1/τ.
    def mul(x, y):
        return [sum(x[j]*y[i-j] for j in range(i+1)) for i in range(min(len(x),len(y)))]
    def div(x, y):
        z = []
        for i in range(len(x)):
            z.append((x[i]-sum(y[j]*z[i-j] for j in range(1,i+1)))/y[0])
        return z
    for name, base in (("dust", [1,4,6,4,1]), ("de Sitter", [1,-2,3,-4,5])):
        for j in range(100):
            f = F(j,100)
            a = list(map(F, base))
            a[0] -= f
            a[1] -= f
            # Logarithmic derivative avoids taking a square root.
            h = div([i*a[i]/2 for i in range(1,5)], a)
            v = [(i+1)*h[i+1]+u for i,u in enumerate(mul(h,h)[:3])]
            defect = 2*v[2]-3*v[0]**2
            z = 3*f/(1-f)
            if name == "dust":
                expected = -15*z*z-10*z**3-27*z**4/16
            else:
                expected = -5*z**3-27*z**4/16
            assert v[0] == 2-z**2/4
            assert defect == expected and (defect < 0) == (j > 0)
            if j == 25:
                print(name, "at f=1/4: V_T", v[0], "defect", defect,
                      "radial coefficient", defect/48)
    print("200 rational tensor pump expansions through fourth order passed")


def quantum():
    # Sparse untruncated ladder states in the Cartesian modes. In units ℏ=1.
    def ladder(vec, i, up):
        result = {}
        for state, c in vec.items():
            n = state[i]
            if not up and not n:
                continue
            dest = list(state)
            dest[i] += 1 if up else -1
            result[tuple(dest)] = c*sqrt(n+int(up))
        return result
    def combine(*pairs):
        result = {}
        for a, vec in pairs:
            for j, x in vec.items():
                result[j] = result.get(j, 0)+a*x
        return result
    def inner(a, b):
        return sum(c.conjugate()*b.get(j, 0) for j, c in a.items())
    def raise_circular(v, helicity, n):
        return combine((1/sqrt(2*n), ladder(v, 0, True)),
                       (helicity*1j/sqrt(2*n), ladder(v, 1, True)))
    count = 0
    for w in (0.5, 1., 2., 4.):
        def q(v, i):
            c = 1/sqrt(2*w)
            return combine((c, ladder(v, i, False)), (c, ladder(v, i, True)))
        def p(v, i):
            c = 1j*sqrt(w/2)
            return combine((-c, ladder(v, i, False)), (c, ladder(v, i, True)))
        xi = (w*w+9/4)/12
        for n in range(7):
            for m in range(5):
                ket = {(0, 0): 1}
                for j in range(n):
                    ket = raise_circular(ket, 1, j+1)
                for j in range(m):
                    ket = raise_circular(ket, -1, j+1)
                assert abs(inner(ket, ket)-1) < 1e-12
                X, T, D = {}, {}, {}
                for i in (0, 1):
                    X = combine((1,X), (1,q(q(ket,i),i)))
                    T = combine((1,T), (1,p(p(ket,i),i)))
                    D = combine((1,D), (.5,p(q(ket,i),i)), (.5,q(p(ket,i),i)))
                # Evaluate dust stress directly before grouping into K and D.
                E = combine((.5,T), (-1.5+12*xi,D), (1.125-6*xi,X))
                P = combine((1,E), (-2*xi,T), (2*xi*w*w,X), (-2*xi,D))
                assert max(abs(inner(ket,E)),abs(inner(ket,P))) < 1e-10
                cov = inner(E,P)
                bound = 16*xi*(3*xi-.5)*w*(1+n+m)
                assert abs(cov.imag+bound) < 1e-9
                ratio = (inner(E,E).real*inner(P,P).real-cov.real**2)/bound**2
                expected = ((1+n+m+2*n*m)/(1+n+m))**2
                assert abs(ratio-expected) < 1e-9
                assert (abs(ratio-1)<1e-9) == (n*m == 0)
                count += 1
    print(count, "two-mode ladder states passed, equality iff one helicity empty on this grid")


if __name__ == "__main__":
    stress()
    tensor()
    quantum()
