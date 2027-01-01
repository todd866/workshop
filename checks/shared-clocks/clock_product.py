"""Numerical controls for CLOCK_PRODUCT.md. Python 3 with NumPy, no data files."""
from math import pi, exp, sqrt, expm1
import numpy as np

ell = 1/655360   # lambda squared
V = 9*32**2/(16*pi**2)
C = 24*59**2*ell


def pair_fft(t, N):
    # Product vacuum in R^2. After the first mask, Fourier transform
    # analytically in x, then on a fine grid in y.
    dy = 28/N
    y = (np.arange(N)-N//2)*dy
    eta = 2*pi*np.fft.fftfreq(N,dy)
    xi = y[:,None]
    h = 1+t*y*y
    psi = np.exp(-.5*(y*y+xi*xi/h))/np.sqrt(pi*h)
    out = np.fft.fft(psi,axis=1)*dy/sqrt(2*pi)
    assert abs(dy*dy*np.sum(psi**2)-2*pi/N*np.sum(abs(out)**2)) < 1e-11
    return 2*pi/N*np.sum(abs(out)**2*np.exp(-t*xi**2*eta**2))


def pair_hermite(t, N):
    # In the N-node Hermite quadrature grid the one-axis transform
    # is diagonal in the Hermite basis, with phase (-i)^n.
    off = np.diag(np.sqrt(np.arange(1,N)/2),1)
    x, U = np.linalg.eigh(off+off.T)
    U = U.T  # rows are positions and columns are Hermite orders
    assert abs(np.dot(U[:,0]**2,x**2)-.5) < 1e-12
    ft = (U * ((-1j)**np.arange(N))) @ U.T
    incoming = np.outer(U[:,0], U[:,0])
    mask = np.exp(-.5*t*np.outer(x,x)**2)
    return np.linalg.norm(mask*(ft @ (mask*incoming) @ ft.T))**2


print("Two silent probes on a product vacuum")
for t in (.001,.025,.1,.5,1.):
    p = pair_fft(t,512)
    ph = pair_hermite(t,160)
    top = 9/(9-expm1(-t*(pi/9)**2))
    print(f"t={t:.3f}  FFT {p:.10f}  Hermite {ph:.10f}  upper {top:.10f}")
    assert abs(p-ph) < 3e-6 and 1-1.25*t < p < top


def weights(j, schedule):
    m = j//2
    amp = [0, .01/m, .01/sqrt(m), .125][schedule]
    return amp, exp(-2*j)/59+amp**2


def fourths(schedule):
    # Two sites with independent F and L oscillators and a single common
    # zero mode. This is a finite control of the moment recursion only.
    # The field state conditional on earlier probe momenta stays Gaussian.
    J = np.kron(np.eye(5),np.array([[0.,1.],[-1.,0.]]))
    cov = np.eye(10)[None,:,:]*.5
    prob = np.ones(1)
    Z = np.array([0.,sqrt(3),-sqrt(3)])
    W = np.array([2/3,1/6,1/6])
    before = []
    total = 0.
    budget = 0.
    work = 0.
    for j in range(2,6):
        e, weight = weights(j, schedule)
        for site in range(2):
            f, g = np.zeros((2,10))
            g[:2] = [exp(-j),-exp(-2*j)]
            ab = sqrt(2*V)*np.array([np.cos(j),np.sin(j)])
            f[2+4*site:4+4*site] = ab
            g[4+4*site:6+4*site] = e*ab
            # Compute mixed fourth moments independently, by Gaussian
            # factorisation in each branch of the momentum quadrature.
            vf, vg, fg = (f @ cov) @ f, (g @ cov) @ g, (f @ cov) @ g
            A, B = sqrt(3*prob @ (vf**2)), sqrt(3*prob @ (vg**2))
            mixed = prob @ (vf*vg+2*fg**2)
            assert mixed <= A*B+1e-10
            mean_g2 = prob @ vg
            reference = (g @ g)/2
            a = sqrt(3)*(f @ f)/2
            b = sqrt(3)*(g @ g)/2
            for u,v,U,R,mf in before:
                a += 3*ell*(f @ J @ u)**2*R
                b += 3*ell*(g @ J @ v)**2*U
                reference += ell*(g @ J @ v)**2*mf
            assert A <= a+1e-10 and B <= b+1e-10
            assert max(A,B/weight) <= 103*exp(C*budget)
            assert abs(mean_g2-reference) < 2e-12
            assert V*e*e <= mean_g2+1e-12 <= weight*103*exp(C*budget)+1e-12
            before.append((f,g,A,B,prob @ vf))
            if site == 0:
                total += ell*mixed
                work += 3*.05/(8*pi)*mean_g2
            # Each fresh Z appears to degree <=4 in subsequent fourth
            # moments, so these three nodes integrate it exactly.
            generator = J @ (np.outer(f,g)+np.outer(g,f))
            S = np.eye(10)+sqrt(ell)*Z[:,None,None]*generator
            assert np.max(abs(S @ J @ S.transpose(0,2,1)-J)) < 1e-12
            cov = (S[:,None] @ cov @ S.transpose(0,2,1)[:,None]).reshape(-1,10,10)
            prob = np.outer(W,prob).ravel()
        budget += weight
    hi = ell*(103*exp(C*budget))**2*budget
    assert abs(prob.sum()-1) < 1e-12 and 0 < total <= hi
    print(f"schedule {schedule}  branches {len(prob)}  mean excitations {total:.10g}  upper {hi:.10g}  F work {work:.10g}")


for schedule in range(4):
    fourths(schedule)
print("Infinite-array bounds for the initial vacuum")
base = exp(-4)/(1-exp(-2))/59
for name,H in (("shared",base),("inverse",base+2e-4*pi*pi/6)):
    loss = ell*(103*exp(C*H))**2*H
    assert H < .0008 and loss < .000014
    print(f"{name}  H={H:.10g}  expected loss <= {loss:.10g}")
