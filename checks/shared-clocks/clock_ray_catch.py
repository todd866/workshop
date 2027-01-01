"""Direct two-chain check for CLOCK_RAY_CATCH.md. Python 3.10+, assertions on."""
from fractions import Fraction as Q
from math import sqrt, fsum
from cmath import exp


def algebra():
    # Parametrise the low eigenvector as (1, r). All quantities are rational.
    for i in range(1001):
        r = Q(i, 3000)
        g = Q(2, 5)*r/(1-r*r)
        lo = Q(1, 2)+g*(1-r)
        hi = Q(7, 5)+2*g-lo
        assert (Q(9, 10)+g)*r-g == lo*r
        assert Q(1, 2) <= lo <= Q(3, 5) and hi <= Q(11, 10)
        assert (hi > 1) == (g > Q(1, 12))
        assert (hi-1)*(1-lo) == Q(3, 5)*(g-Q(1, 12))
        if hi > 1:
            assert 5 < 3+hi+1/hi < Q(81, 16)
    assert Q(16, 9)/(3+lo)*(1-1/hi**2)*r*r/(1+r*r) == Q(28, 3267)


def run(g, delta, steps, size=14, stop=True):
    # Truncate far beyond the excursion during [-1/2,1/2].
    s = sqrt(.04+g*g)
    r, lo, hi = g/(.2+s), .7+g-s, .7+g+s
    omega = sqrt(3+hi+1/hi)
    lead = (1-1/hi**2)*r*r/(1+r*r)*16/(9*(3+lo))
    dt = 1/steps
    n = 2*size

    def stiffness(q):
        a = [3*x for x in q]
        for j in range(n-2):
            a[j] -= q[j+2]
            a[j+2] -= q[j]
        a[0] += .5*q[0]+g*(q[0]-q[1])
        a[1] += .9*q[1]+g*(q[1]-q[0])
        return a

    # Taylor series of the FREE incoming solution at -1/2.
    term = [1+delta, r*(1+delta)]+[0.]*(n-2)
    q, v = term.copy(), [0.]*n
    for k in range(1, 18):
        term = [-.25*x/(2*k*(2*k-1)) for x in stiffness(term)]
        q = [x+y for x,y in zip(q,term)]
        v = [x-4*k*y for x,y in zip(v,term)]
    assert max(q) < 1
    psi = [sqrt((1-1/hi**2)/(1+r*r))*(-1/hi)**j*u
           for j in range(size) for u in (-r,1)]

    def energy(z):
        x = z[:n]
        return (fsum(v*v for v in z[n:2*n])+fsum(u*v for u,v in zip(x,stiffness(x)))
                + (sum(max(0.,t-1)**2 for t in x[:2]) if stop else 0.))/2

    def bound(z):
        pos = fsum(u*v for u,v in zip(z[:n],psi))
        vel = fsum(u*v for u,v in zip(z[n:2*n],psi))
        return (vel**2+omega**2*pos**2)/2

    def rhs(t,z):
        a = [-x for x in stiffness(z[:n])]
        f = max(0., z[0]-1) if stop else 0.
        assert z[1] < 1
        a[0] -= f
        return z[n:2*n]+a+[f*exp(-1j*omega*t)]

    def add(z,h,d):
        return [x+h*y for x,y in zip(z,d)]

    z = q+v+[0j]
    initial = energy(z)
    assert bound(z) < 1e-28
    assert abs(initial-(1+r*r)*(3+lo)*(1+delta)**2/2) < 1e-12
    for j in range(steps):
        t = j*dt-.5
        a = rhs(t,z)
        b = rhs(t+dt/2,add(z,dt/2,a))
        c = rhs(t+dt/2,add(z,dt/2,b))
        d = rhs(t+dt,add(z,dt,c))
        z = [v+dt*(p+2*q+2*r+s)/6 for v,p,q,r,s in zip(z,a,b,c,d)]
    assert max(z[:2]) < 1
    assert abs(energy(z)-initial) < 1e-8
    result = bound(z)
    assert abs(result-psi[0]**2*abs(z[-1])**2/2) < 1e-18
    if not stop or delta < 0:
        assert result < 1e-26
        return 0., 0.
    assert .4*delta**1.5 <= z[-1].real <= 8*delta**1.5
    return result/delta**3, lead


def main():
    algebra()
    run(.15, .004, 2048, stop=False)
    run(.15, -.004, 2048)
    for g in (.09, .12, .15):
        error = 1.
        for d in (.004, .002, .001, .0005):
            val, limit = run(g,d,4096)
            assert abs(val/limit-1) < error
            error = abs(val/limit-1)
            print(f"g={g:.2f} excess={d:.4f} scaled={val:.9f} limit={limit:.9f}")
        assert error < .004
        refined, _ = run(g,d,8192,20)
        assert abs(refined/val-1) < .0001
    # Exactly the same excess ENERGY allocated to one, two or four pairs.
    total = 2*((1+.004)**2-1)
    one = run(.15, .004, 8192)[0]*.004**3
    for m in (2, 4):
        d = sqrt(1+total/(2*m))-1
        assert abs(2*m*((1+d)**2-1)-total) < 1e-14
        share = m*run(.15,d,8192)[0]*d**3
        print(f"pairs={m}, ratio={one/share:.6f}, limiting ratio={m*m}")
        assert .98 < one/share/(m*m) < 1.
    print("1001 rational cases and 20 integrations passed")


if __name__ == "__main__":
    main()
