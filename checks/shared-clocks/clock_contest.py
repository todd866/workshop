"""Check competing null fronts. Python 3 and NumPy. See CLOCK_CONTEST.md."""
from math import exp, sqrt, pi, log, log1p, ceil
from fractions import Fraction as Q
from math import comb
import numpy as np
from clock_core import expansion, rk4, by_field


def discrete_check():
    """Compare radial shell with first arrivals on complete collinear grids."""
    count = 0
    for D in range(1, 20):
        for s in range(0, D+1):
            for y in range(-2*D-2, 2*D+3):
                wins = any(s+abs(x-y) < abs(x) for x in range(-D, D+1))
                assert wins == (s < abs(y) < 2*D-s)
                count += 1
    print("First arrivals on integer radii:", count)


def polynomial_check():
    # Expand in the forward variable u, independent of the reverse primitives.
    def integrate(a, b, L):
        return sum(Q(c*comb(3,j)*a**(3-j)*b**j*L**(k+j+1), k+j+1)
                   for k, c in enumerate((1,2,1)) for j in range(4))
    for j in range(1, 200):
        L = Q(j, 7)
        one = integrate(L, -1, L)
        full = integrate(2*L, -1, L) - integrate(0, 1, L)
        assert 60*one == L**4*(15+6*L+L*L)
        assert 60*full == L**4*(210+132*L+32*L*L)
        assert 14 < full/one < 32
    print("Free-plateau exact rational comparisons: 199")


def de_sitter():
    # True finite-time target, not the infinite-radius formula cut off at N.
    # u in e-folds, d in units of h^(-1), C=1.
    for N in (2., 8., 24., 64.):
        q, w = np.polynomial.legendre.leggauss(96)
        u = (1+q)*(N/2)
        d = -np.expm1(u-N)
        D = -np.expm1(-N)
        def moment(b):
            return N if b == 0 else np.expm1(b*N)/b
        def integral(r, k):
            return sum((-1)**i*comb(k,i)*exp(-i*N)*moment(i-r)
                       for i in range(k+1))
        for p in (0, 1, 2, 3, 4):
            point = N/2*np.dot(w, np.exp(-p*u)*d**3)
            area = 6*D**2*N/2*np.dot(w, np.exp((2-p)*u)*d)
            assert np.isclose(point, integral(p,3), rtol=1e-11, atol=1e-13)
            assert np.isclose(area, 6*D**2*integral(p-2,1), rtol=1e-11, atol=1e-13)
    print("Finite de Sitter quadrature vs exponential sums: 20 pairs")


def weak_core(g, ds, h=.5):
    # Same unstable potential as clock_core.py. Stop at x=1.
    # Parameter s=log(1+x/g) and y=v/(x+g). No small difference of large radii.
    def rhs(s, state):
        y, n = state
        z = g*exp(s)
        x, v = z-g, z*y
        H = h*expansion(x,v)[0]
        return x*(1-x)**2/v-3*H-y, H/y

    end = log1p(1/g)
    steps = 2*ceil(end/ds/2)
    ds = end/steps
    path = np.empty((steps+1, 2))
    state = (1., 0.)
    path[0] = state
    for i in range(steps):
        state = rk4(rhs, i*ds, state, ds)
        path[i+1] = state
    y, n = path.T
    assert np.all(y>0) and np.all(np.diff(n)>0)
    # Simpson on pairs of subintervals, with a one-sided mid-panel correction.
    f = np.exp(-n)/y
    panels = (f[:-2:2] + 4*f[1::2] + f[2::2])*(ds/3)
    rem = np.zeros_like(f)
    rem[:-2:2] = np.cumsum(panels[::-1])[::-1]
    rem[1::2] = rem[2::2]+ds*(-f[:-2:2]+8*f[1::2]+5*f[2::2])/12
    D = rem[0]
    d = np.exp(n)*rem
    assert 2*D < 3/h and np.all(d >= 0)
    def area(z):
        f = z/y
        return (ds/3)*np.sum(f[:-2:2] + 4*f[1::2] + f[2::2])

    v, final_n, J, time = by_field(h, g, 0.003)
    assert abs(n[-1]-final_n) < 1e-6
    assert abs((1-exp(-final_n))/h-J-D) < 1e-6
    assert abs(time-area(np.ones_like(n))) < 1e-6
    assert abs(v-y[-1]*(1+g)) < 1e-7
    vals = [final_n, h*D]
    for p in (0, 1, 2, 3):
        point = h**4 * area(np.exp(-p*n)*d**3)
        shell = 2*point + 6*D**2*h**4*area(np.exp((2-p)*n)*d)
        vals.extend((point,shell))
    return np.array(vals)


def weak_tests():
    print("Scalar at entry, h=0.5, hR=3, exposures divided by C")
    print("g       log a*    hD       point(1)   all(1)    all(2)/log a*  all(3)")
    rows = []
    for k in (2,4,8,16,24,32):
        a = weak_core(10.**(-k), .004)
        b = weak_core(10.**(-k), .002)
        assert np.allclose(a,b,atol=1e-7,rtol=1e-7)
        rows.append(b)
        print(f"1e-{k:<2} {b[0]:9.4f} {b[1]:9.6f} {b[4]:10.6f} {b[5]:10.3e} "
              f"{b[7]/b[0]:11.6f} {b[9]:13.6f}")
    a, b = rows[-2:]
    # Check the leading slopes by taking differences across the two longest delays.
    dn = b[0]-a[0]
    assert abs((b[2]-a[2])/dn-1)<1e-5
    assert abs((log(b[3])-log(a[3]))/dn-2)<1e-5
    assert abs((log(b[5])-log(a[5]))/dn-1)<1e-5
    assert abs((b[7]-a[7])/dn-6)<1e-5
    assert abs(b[4]-1)<1e-5 and abs(b[9]-20/3)<1e-5
    print("Two step sizes, six kicks. Late slopes and finite limits passed.")


if __name__ == "__main__":
    discrete_check()
    polynomial_check()
    de_sitter()
    weak_tests()
