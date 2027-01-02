"""Quadrature and a separate finite pair check. Units G=c=hbar=1."""
from cmath import exp as phase
from math import pi, sqrt, cos, sin, fsum, exp, expm1


def mass(u):
    return u-u*u/12


def experiment(m, e, q=1.):
    # Integrate the half-normal variable in log coordinates.
    R, dt = 6., 12.
    zs = [exp((j+.5)/m) for j in range(-28*m, 3*m)]
    mix = [(sqrt(2/pi)*z*exp(-z*z/2)*(-expm1(-q*z*z))/m,
            expm1(-q*z*z/2)**2, 4*exp(-q*z*z/2)) for z in zs]
    weights = []
    for j in range(8*m):
        t = (j+.5)/(8*m)
        x = pi*t**4
        s = sin(x/2)**2
        w = 2*t**3/(8*m)*fsum(a/(b+c*s) for a,b,c in mix)
        for sign in (-1, 1):
            U = R*(1-sqrt(1-2*(1.5+sign*x/dt)/R))
            assert e < U and R/(1-(U+e)/R) < dt
            weights.append((w,U))
    norm = fsum(w for w,_ in weights)
    assert abs(norm-1) < .0001
    def avg(f):
        return sum(w*f(u) for w,u in weights)/norm
    def states(k):
        def amp(u, a):
            return phase(-1j*k*dt*mass(u+a))
        base = abs(avg(lambda u: amp(u,0)))**2
        mixed = sum(abs(avg(lambda u: amp(u,a)))**2 for a in (-e,e))/2
        overlap = avg(lambda u: amp(u,e)*amp(u,-e).conjugate())
        purity = (1+abs(overlap)**2)/2
        plus = avg(lambda u: (amp(u,e)+amp(u,-e))/2)
        minus = avg(lambda u: (amp(u,e)-amp(u,-e))/2)
        assert abs(abs(plus)**2+abs(minus)**2-mixed)<1e-12
        assert abs(base-1/(1+q*k)) < .0001
        return base, mixed, purity
    return [states(k) for k in range(1,9)]


if __name__ == "__main__":
    for e in (0, .36, .72):
        coarse, fine = experiment(64,e), experiment(128,e)
        err = max(abs(x-y) for a,b in zip(coarse,fine) for x,y in zip(a,b))
        print(e, "first", fine[0], "max grid change", err)
        assert err < .0001
        if e:
            assert fine[0][2] < .999
            assert any(y>x for x,y,_ in fine)
        else:
            assert all(abs(x-y)<1e-12 and abs(p-1)<1e-12 for x,y,p in fine)
    for j in range(1,101):
        u, v = 1+j/100, 2.5-j/200
        for a in (-.72,.72):
            x = mass(u+a)-mass(v+a)
            y = (1-2*a/(12-u-v))*(mass(u)-mass(v))
            assert abs(x-y)<1e-13
