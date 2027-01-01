"""Characteristic integration of the radial shell. Only NumPy is required.

This measures the incoming derivative on q=0. Twice this value is a
lower bound at the centre for p>1, and equals it in the late free region.
"""
import numpy as np


def integrate(k, strength, n, m, decades=8):
    # Resolve the leading edge y=1+q near 0 even for very large p.
    y = np.expm1(np.linspace(0., 16., n+1)) / np.expm1(16.)
    widths = np.diff(y) * 0.5
    def primitive(z):
        a = np.empty_like(z)
        a[0] = 0.
        a[1:] = np.cumsum((z[:-1] + z[1:])*widths)
        return a

    def source(p, w):
        diameter = p+1-y
        u = np.divide(2*w, diameter, out=np.zeros_like(w), where=diameter > 0)
        return primitive(0.25*w*np.maximum(0., 1-u)**2)

    def rk4(F, x, w, h):
        a = F(x, w)
        b = F(x+h/2, w+(h/2)*a)
        c = F(x+h/2, w+(h/2)*b)
        d = F(x+h, w+h*c)
        return w + h*(a+2*b+2*c+d)/6

    # 0 < p < 1. Split off the exact free solution from the kick.
    def initial(p):
        return strength/(4*(k+1)) * np.maximum(0., (y*(2-y))**(k+1) -
                                              max(0., 1-p*p)**(k+1))

    # Integrate on the triangle y>=1-p. Suppress quadrature leakage
    # at nodes that have no Cauchy data yet.
    def rhs(p, correction):
        z = np.where(y >= 1-p, initial(p) + correction, 0.)
        return np.where(y >= 1-p, source(p, z), 0.)

    extra = np.zeros_like(y)
    for j in range(m):
        extra = rk4(rhs, j/m, extra, 1/m)
    w = initial(1.) + extra
    if strength == 0:
        assert not np.any(w)
    assert np.all(w >= 0.)
    assert np.all(w <= 1.30*initial(1.)+1e-18)

    # p>=1. Integrate the nonlinear equation directly in log p.
    out = {}
    step = np.log(10.)/m
    def scaled(z, w):
        p = np.exp(z)
        return p*source(p, w)
    for j in range(m*decades):
        w = rk4(scaled, j*step, w, step)
        if (j+1) % m:
            continue
        p = 10.**((j+1)//m)
        u = 2*w/(p+1-y)
        A = source(p, w)[-1]
        assert np.all(np.diff(w) >= -1e-14)
        edge = np.interp(1., u, y) if u[-1] >= 1 else np.nan
        out[p] = np.array([2*A, u[-1], edge])
    return out


def horizon(x, mu, steps):
    # x = H R, mu = 2 G M H. Compactify the improper ray integral
    # by z=1/(H r). Then invert the normal geodesic integral.
    z = np.linspace(0., 1./x, steps+1)
    v = np.sqrt(1. + mu*z**3)
    f = 1./(v*(z+v))
    reach = (f[0]+f[-1]+4.*f[1:-1:2].sum()+2.*f[2:-1:2].sum())/(3.*steps*x)
    if mu == 0.:
        return x*np.exp(reach)
    init = np.arcsinh(x**1.5/np.sqrt(mu))
    return (np.sqrt(mu)*np.sinh(init + 1.5*reach))**(2./3.)


def report():
    assert integrate(4, 0., 128, 24, 2)[100.][0] == 0
    print("k  amplitude  p          twice incoming   shell u(q=0)     width to u=1  coarse/fine change")
    for k, amp in [(3,1e-4),(6,1e-4),(3,1e-8)]:
        coarse = integrate(k, amp, 8192, 192)
        fine = integrate(k, amp, 16384, 384)
        for p in fine:
            signal, inside, width = fine[p]
            error = abs(signal-coarse[p][0])
            width_text = f"{width:12.5g}" if np.isfinite(width) else "     pending"
            print(f"{k}   {amp:.0e}    {p:9.0f}      {signal:11.6f}      {inside:11.6f}   {width_text}  {error:.3g}")
            assert error < 0.005*max(signal,1.)
        assert fine[1e8][0] > fine[1e6][0] > fine[1e4][0] > 1
        assert fine[1e8][2] < fine[1e6][2] < fine[1e4][2] < 1
    print("Third resolution. Compare incoming lower bounds and q=0 phases.")
    strong = integrate(3, 1e-4, 32768, 512, 4)
    weak = integrate(3, 1e-8, 32768, 512, 4)
    for p in (1000., 10000.):
        print(f"p={p:.0f} strong {strong[p][0]:.5f} {strong[p][1]:.5f}, "
              f"weak {weak[p][0]:.5f} {weak[p][1]:.5f}")
    assert np.all(strong[1000][:2] > weak[1000][:2])
    assert np.all(strong[10000][:2] < weak[10000][:2])
    print("Exterior horizons. H R, 2 G M H, critical H r0, lower, upper")
    for x in (0.2, 1., 5.):
        for mu in (0., 0.001, 0.1):
            estimate = horizon(x, mu, 4096)
            assert abs(estimate-horizon(x, mu, 2048)) < 1e-9
            low, high = x+1, 1+np.sqrt(x*x+mu/x)
            assert low-1e-10 <= estimate <= high+1e-10
            print(f"{x:3.1f} {mu:6.3f} {estimate:12.8f} {low:12.8f} {high:12.8f}")
    print("Zero-seed control, resolution and causal bounds passed.")


if __name__ == '__main__':
    report()
