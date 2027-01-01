"""Numerical controls for CLOCK_MASS_TRACE.md. Only NumPy is required."""
from math import ceil, erf, exp, gamma, log, pi, sqrt

import numpy as np
from numpy.polynomial.legendre import leggauss


def coefficient(delta):
    return gamma(delta)*gamma(1.5-delta)/(4*pi**2.5)


def kernel(d, q, delta, step):
    """Equal-time covariance via the Euler integral, with w = exp(y)."""
    y = step*np.arange(-ceil(135/step), ceil(86/step))
    base = np.exp(delta*y + (delta-3)*np.logaddexp(0., y))
    log_z = 2*np.log(d/(2*q))
    correction = np.logaddexp(0., y[None, :] - log_z[:, None])
    integral = np.exp((1-delta)*correction) @ base * step
    return (2-delta)/(16*pi*pi) * (2/d)**(2*delta) * integral


def distances(h, order):
    """Integrate r and s analytically at a fixed chord length.

    End panels use the scaled distance to avoid subtraction at the thin rim.
    At the middle panel use log d to resolve both the UV and macroscopic scales.
    """
    g, weights = leggauss(order)
    u = (g+1)/2
    d = 2*h*u
    yield d, h*weights*(2*u-u*u)
    count = ceil(log((1-h)/h)/2)
    grid = np.linspace(log(2*h), log(2-2*h), count+1)
    for lo, hi in zip(grid[:-1], grid[1:]):
        d = np.exp(lo+(hi-lo)*u)
        yield d, weights*d*(hi-lo)/2
    yield 2-2*h+2*h*u, h*weights*(1-u*u/2)
    yield 2+2*h*u, h*weights*(1-u)**2/2


def shell(q, delta, order, step):
    h = q/32
    ds, ws = zip(*distances(h, order))
    d, w = np.concatenate(ds), np.concatenate(ws)
    w = w*d/2
    assert abs(w.sum()-1) < 2e-13
    exact = kernel(d, q, delta, step)
    leading = coefficient(delta)*d**(-2*delta)
    if delta == 1:
        np.testing.assert_allclose(exact, 1/(4*pi*pi*d*d), rtol=1e-12)
        assert abs(8*pi*pi*(w @ exact) - log(1/h)-1.5) <= h*h+2e-12
    if 0 < delta < 1:
        excess = q**(2-2*delta)/(4*pi*pi*d*d)
        assert np.all(exact >= leading*(1-2e-12))
        assert np.all(exact <= (leading+excess)*(1+2e-12))
    if delta == 0.5:
        baseline = (1-h/3)/(4*pi*pi)
        assert abs(w @ leading - baseline) < 2e-14
        assert w @ exact <= baseline+q/(8*pi*pi)*(log((1+h)/h)+1.5)+2e-14
    return float(w @ exact)


def success(variance):
    return (1+erf(0.05/sqrt(2*variance)))/2


def kick_controls():
    """Check the real-space impulse against mode evolution at M=5/4.

    Evolve y=exp(u/2) phi, with y(0)=0 and y'(0)=1. No Hankel
    functions or Wightman kernel enter the ODE integrator.
    """
    k = np.array([0., 0.1, 0.5, 1., 2., 4., 7., 11., 15., 20.])

    def rhs(u, state):
        y, v = state
        return np.array([v, -2*v-k*k*exp(-2*u)*y])

    state = np.array([np.zeros_like(k), np.ones_like(k)])
    dt = 1/1024
    for j in range(17*1024):
        u = j*dt
        a = rhs(u, state)
        b = rhs(u+dt/2, state+a*dt/2)
        c = rhs(u+dt/2, state+b*dt/2)
        d = rhs(u+dt, state+c*dt)
        state += dt/6*(a+2*b+2*c+d)
    node, weight = leggauss(96)
    r = np.sin(pi*(node+1)/4)
    transform = np.sinc(k[:, None]*r/pi) @ (weight*r*r/2)
    np.testing.assert_allclose(state[0], transform, atol=2e-10, rtol=0)
    print("Radial impulse kernel agrees with 10 ODE modes within 2e-10.")
    print("Radius    energy infimum    smooth bump energy for A=0.05")
    for radius in (0.2, 0.1, 0.05, 0.025, 0.0125):
        # Use r=a*t^2 so the square root at r=0 is smooth in t.
        t = (node+1)/2
        r = radius*t*t
        dr = radius*t*weight
        bump = np.exp(-1/(1-t**4))
        w = np.sqrt(2*r-r*r)
        area = radius**2-radius**3/3
        assert abs(dr @ (w*w)/area-1) < 1e-13
        sign = dr @ (bump*r*w)/pi
        energy = 2*pi*(dr @ ((bump*r)**2))*(0.05/sign)**2
        minimum = 2*pi**3*0.05**2/area
        assert energy > minimum
        print(f"{radius:6.4f}   {minimum:14.6f}     {energy:15.6f}")


def main():
    print("Single signed shell on 3+1 de Sitter, A=0.05, h=q/32")
    print("Euler integral and chord quadrature. No detector noise.")
    print("Delta   M       e-folds      variance       success")
    largest = 0.
    for delta in (0.4, 0.5, 0.9, 1., 1.2):
        for n in (2, 5, 10, 20):
            coarse = shell(exp(-n), delta, 28, 0.22)
            fine = shell(exp(-n), delta, 56, 0.11)
            largest = max(largest, abs(coarse/fine-1))
            print(f"{delta:4.1f}   {delta*(3-delta):4.2f}     {n:3d}      "
                  f"{fine:12.8f}    {success(fine):.8f}")
        if delta < 1:
            limit = coefficient(delta)*2**(-2*delta)/(1-delta)
            print(f"              limit     {limit:12.8f}    {success(limit):.8f}")
        else:
            print("              limit              inf    0.50000000")
    assert largest < 2e-7
    print(f"Largest relative quadrature change {largest:.2e}")
    print("Leading spherical term, mass-two control and kernel bounds passed.")
    kick_controls()


if __name__ == "__main__":
    main()
