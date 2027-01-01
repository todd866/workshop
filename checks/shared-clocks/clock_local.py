"""Checks for CLOCK_LOCAL.md. Use Python 3 with NumPy."""
from math import exp, pi, sqrt, cosh, log, asinh
import numpy as np

q = exp(-1)
T = 1-q
r = 1/32
b = q*r
free = 6*q*(1-q*q/5)/(pi*T)
tail = cosh(1/q-1)/(8*pi*q)


def radial_field(M, cells):
    # Finite differences for u(t,R)=R times the spatially averaged retarded
    # response to the first ball. Odd radial extension, dt=dx, cell centres.
    dt = r/cells
    L = int(1.4/dt)+2
    x = (np.arange(-L,L)+.5)*dt
    old = np.zeros_like(x)
    now = dt*x*(np.abs(x)<r)/(4*pi*r**3/3)
    def read(amp):
        z = x-T
        # Integrate the second ball by exact weights for piecewise constant u.
        lo = np.clip(z-dt/2,-b,b)
        hi = np.clip(z+dt/2,-b,b)
        w = b*b*(hi-lo)-(hi**3-lo**3)/3
        return q*3/(4*T*b**3)*np.dot(w,amp)
    n = 1
    while n*dt < T:
        nxt = np.zeros_like(now)
        nxt[1:-1] = (now[2:]+now[:-2]-old[1:-1]
                     -dt**2*(M-2)/(1-n*dt)**2*now[1:-1])
        old, now = now, nxt
        n += 1
    return read(now)*(1-(n-T/dt))+read(old)*(n-T/dt)


def green_average(M, order):
    # Independent integration of the direct and interior parts of the
    # 3+1 de Sitter retarded Green function using the two-ball overlap.
    nodes, weights = np.polynomial.legendre.leggauss(order)
    def integrate(lo, hi):
        s = (lo+hi)/2+(hi-lo)/2*nodes
        V, W = 4*pi*r**3/3, 4*pi*b**3/3
        lens = (np.full_like(s,W) if lo == 0 else
                pi*(r+b-s)**2*(s*s+2*s*(r+b)-3*(r-b)**2)/(12*s))
        radial = 4*pi*s*s*lens/(V*W)
        R = T-s[:,None]*(1-nodes)/2
        z = (R**2-T*T)/(4*q)
        # 2F1(3/2+nu,3/2-nu;2;z), nu^2=9/4-M. |z| < .04 here.
        series = np.ones_like(z)
        term = np.ones_like(z)
        for k in range(18):
            term *= z*(k*k+3*k+M)/((k+1)*(k+2))
            series += term
        assert np.max(np.abs(term)) < 1e-20
        interior = -(M-2)/(8*pi)*((R*series) @ weights)/(4*T)
        sphere = q/(8*pi*T*s)
        return (hi-lo)/2*np.dot(weights, radial*(sphere+interior))
    return integrate(0.,r-b)+integrate(r-b,r+b)


def kernel_test():
    # Nyström discretisation of the two-pulse effect. Check top eigenvalue
    # and predicted squeezed ground state without assuming a Gaussian input.
    x = np.arange(-240,241)*.04
    for a in (.05,.25,.5,1.,2.,4.):
        u = x[:,None]
        K = .04*np.exp(-a*(u*u+x*x)/2-(u-x)**2/(4*a))/sqrt(4*pi*a)
        val, vec = np.linalg.eigh(K)
        ground = np.exp(-sqrt(1+a*a)*x*x/2)
        assert abs(val[-1]-exp(-asinh(a))) < 2e-12
        assert abs(abs(ground @ vec[:,-1])/np.linalg.norm(ground)-1) < 2e-12
    print("Six kernel eigenvalues and ground states checked, tolerance 2e-12")


def matrix_test():
    # Direct vacuum covariance updates for two dense, commuting layers,
    # in the input squeezed along the right directions for the optimal state.
    rng = np.random.default_rng(536)
    for n in range(1,9):
        for _ in range(20):
            U = np.linalg.qr(rng.standard_normal((n,n)))[0]
            V = np.linalg.qr(rng.standard_normal((n,n)))[0]
            c = rng.uniform(.01,3.,n)
            X, Y = U*np.sqrt(c), V*np.sqrt(c)
            S = np.diag(1/(2*np.sqrt(1+c*c)))
            first = np.linalg.slogdet(np.eye(n)+2*X @ S @ X.T)[1]
            after = np.diag(np.sqrt(1+c*c)/2)+X.T @ X/2
            second = np.linalg.slogdet(np.eye(n)+2*Y @ after @ Y.T)[1]
            s = np.linalg.svd(X @ Y.T,compute_uv=False)
            assert abs((first+second)/2-np.arcsinh(s).sum()) < 1e-10
    print("160 mixed layers checked against singular values")


def report():
    kernel_test()
    matrix_test()
    assert free-tail > .5
    print(f"Free propagation {free:.9f}, uniform tail <= {tail:.9f}")
    print("M      Green        radial PDE (32,64,128 cells per first radius)")
    for M in (2.,2.25,2.5,2.75,3.):
        g = green_average(M,32)
        assert abs(g-green_average(M,20)) < 1e-12
        assert abs(g-free)<=tail
        if M==2:
            assert abs(g-free)<1e-12
        vals = [radial_field(M,n) for n in (32,64,128)]
        print(f"{M:4.2f}   {g:.9f}  " + "  ".join(f"{v:.9f}" for v in vals))
        assert abs(vals[-1]-g)<.0001 and abs(vals[-1]-g)<abs(vals[0]-g)
    pairs = 4*exp(20)/9
    c = .05*r**3/2
    print(f"Layer 10 packing lower bound {pairs:.4f}, conservative c {c:.10g}")
    print(f"All silent log10 bound {-pairs*asinh(c)/log(10):.6f}")
    assert pairs*asinh(c)>70*log(10)


if __name__ == '__main__':
    report()
