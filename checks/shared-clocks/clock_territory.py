"""Checks for CLOCK_TERRITORY.md. Python 3 and NumPy, no external data."""
from math import exp, pi, log
import numpy as np

r, g0, p = 1/32, 1/20, 2
V = 9/(16*pi*pi*r*r)
B = r**3*g0*exp(-2*p)/(1-exp(-p))
z = V*B
loss = z*(1+4*z)
assert V < 59 and B/r**3 < .0011 and loss < 2e-6
print(f"V={V:.8f}  B={B:.10g}  expected lost fraction <= {loss:.10g}")
print(f"Pr(surviving fraction > .999) >= {1-1000*loss:.9f}")
work = 3*g0/(8*pi)*(1+exp(-p))*4/9
print(f"mean injected energy per block in [{work:.9f}, {4*work:.9f}]")
for u in (2, 10, 20, 50):
    bound = 3*(3+1.5)*g0/(8*pi)*sum(exp(j-u-p*j) for j in range(2,u+1))
    print(f"u={u:2d}  unit-ball mean excess energy <= {bound:.8g}  (M=3)")


def gaussian_test():
    # One shared mode, arbitrary directions. Compare conditioning with the
    # vacuum overlap of all selected probes in a joint covariance matrix.
    rng = np.random.default_rng(2701)
    J = np.array([[0., 1.], [-1., 0.]])
    trials = 0
    for n in (2, 5, 11):
        for _ in range(128):
            dim = 2 + 2*n
            v = rng.normal(size=(n,2)) * 10**rng.uniform(-2., .1)
            use = rng.random(n) < .55
            use[-1] = True
            S = np.eye(dim)
            cond = .5*np.eye(2)
            log_prob = 0.
            total = 0.
            for i, x in enumerate(v):
                a, b = 2+2*i, 3+2*i
                # P_i is left alone. The x quadrature commutes with itself.
                S[a] += np.sqrt(2)*x @ S[:2]
                S[:2] += np.sqrt(2)*np.outer(J @ x, S[b])
                q = x @ cond @ x
                h = .5*(x @ x) + sum((x @ J @ y)**2 for y in v[:i])
                assert -1e-10 <= q <= h+1e-9
                # Projecting the outgoing probe onto vacuum halves the
                # conjugate kick variance compared to tracing it out.
                cond += (.5 if use[i] else 1.)*np.outer(J @ x,J @ x)
                if use[i]:
                    log_prob -= .5*log(1+2*q)
                    total += h
                    # Adding the kick to cond leaves cond @ x unchanged.
                    cond -= np.outer(cond @ x,cond @ x)/(q+.5)
            A = S[2:][np.repeat(use,2)]
            sign, ld = np.linalg.slogdet(.5*(A @ A.T + np.eye(len(A))))
            assert sign > 0 and abs(log_prob + ld/2) < 2e-9
            assert log_prob >= -total-1e-11
            trials += 1
    print(f"Gaussian marginals, including unobserved kicks: {trials} passed")


gaussian_test()


def free_ratio(tau):
    # At M=2 the outgoing wave has compact support |x-tau|<r here.
    # Directly integrate its energy, splitting where the solid angle changes.
    a = 1/(1-tau)
    nodes, weights = np.polynomial.legendre.leggauss(24)
    cuts = sorted({tau-r, tau+r, np.clip(1/a-tau,tau-r,tau+r)})
    result = 0.
    for lo, hi in zip(cuts, cuts[1:]):
        y = (hi+lo+(hi-lo)*nodes)/2
        d = y-tau
        U = (r*r-d*d)/4
        angle = np.clip((1/a**2-d*d)/(4*y*tau),0,1)
        density = (d/2-a*U)**2 + (-d/2-U/y)**2 + 2*(a*U)**2
        result += (hi-lo)/2*np.dot(weights,angle*density)
    return 3*result/(a*r**3)


def pulse(M, cells):
    # One unit velocity kick at a=1. U=x*w is odd in comoving radius x.
    # Use dt/dx=1/2. Evaluate energy in a displaced ball following the null front.
    dx = r/cells
    dt = dx/2
    size = round(1.125/dx)
    x = (np.arange(-size,size)+.5)*dx
    y = x[size:-1]
    old = np.zeros_like(x)
    now = dt*x*(np.abs(x)<r)
    values = []
    for step in range(1,round(.9375/dt)+1):
        tau = step*dt
        a = 1/(1-tau)
        nxt = np.zeros_like(x)
        nxt[1:-1] = ((1.5-dt**2*(M-2)*a*a)*now[1:-1]
                     + .25*(now[2:]+now[:-2]) - old[1:-1])
        if tau in (.25,.5,.75,.875,.9375):
            U = now[size:-1]
            Ut = (nxt[size:-1]-old[size:-1])/(2*dt)
            Uy = (now[size+1:]-now[size-1:-2])/(2*dx)
            density = (Ut-a*U)**2+(Uy-U/y)**2+M*a*a*U**2
            weight = np.clip((1/a**2-(y-tau)**2)/(4*y*tau),0,1)
            ratio = 3*dx*np.dot(weight,density)/(a*r**3)
            assert 0 < ratio <= (M+1.5)/a
            if M == 2:
                # Integral of the odd initial velocity on [y-tau, y+tau].
                exact = (np.maximum(0,r*r-(y-tau)**2) -
                         np.maximum(0,r*r-(y+tau)**2))/4
                assert np.linalg.norm(exact-U) < (2/cells)*np.linalg.norm(exact)
            values.append(ratio)
        old, now = now, nxt
    return np.array(values)


print("E(ball)/E(kick) at a=4/3,2,4,8,16. Ball centre follows wavefront.")
for mass in (2,2.5,3):
    series = [pulse(mass,c) for c in (32,64,128)]
    drift = max(abs(series[2]/series[1]-1))
    assert drift < .02
    assert drift < max(abs(series[1]/series[0]-1))
    if mass == 2:
        ref = np.array([free_ratio(t) for t in (.25,.5,.75,.875,.9375)])
        errors = [max(abs(row/ref-1)) for row in series]
        print("M=2 max relative energy error vs outgoing wave", *[f"{e:.3%}" for e in errors])
        assert errors[2] < .02 and errors[2] < errors[1] < errors[0]
    print(f"M={mass:.1f}", *(f"{v:.7f}" for v in series[2]),
          f"max relative change, 64 to 128 cells/radius {drift:.3%}")
