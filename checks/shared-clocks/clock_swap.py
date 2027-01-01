"""Exchange-paired oscillator branches. NumPy, two radial ladders."""
from math import exp, sqrt, sin, fsum
import numpy as np


def predicted(a, contrast=1):
    n = 1024
    def rate(u):
        return .75*contrast*exp(-4*u)/sqrt(1+exp(2*u)/6)
    return sin(a/n*fsum(rate((j+.5)*a/n) for j in range(n)))


def paired(N, m, steps, contrast=1):
    # Use a common parity basis after exchanging the second branch.
    # contrast zero means equal couplings (1/2, 1/2).
    C = 24*N**1.5
    k = np.arange(m)
    def group(odd):
        top = np.diag(np.sqrt((k[:-1]+1)*(k[:-1]+N*(1+2*odd)/4)),1)
        z = (np.diag(N*(1+2*odd)/4+2*k)+top+top.T)/(12*N)
        return z, 1j*(top.T-top)
    a, b = group(0), group(1)
    I = np.eye(m)
    left, right = np.kron(a[0], I), np.kron(I, b[0])
    B = np.kron(a[1], I)+np.kron(I, b[1])
    diag = 1/6+(k[:,None]+k[None,:]).flatten()/(3*N)
    potentials = [np.linalg.eigh((left+right+t*(left-right))/2)
                  for t in (contrast, -contrast)]
    states = [np.eye(m*m)[0].astype(complex) for _ in potentials]
    out = []
    dt = .2/steps
    for j in range(steps):
        u = (j+.5)*dt
        base = 1+exp(2*u)*diag
        d = 36*exp(-6*u)/C
        for i,(z,V) in enumerate(potentials):
            y = d*exp(2*u)*z
            eig,Q = np.linalg.eigh(np.diag(base)-(V*(y/(1+y))) @ V.T)
            H = (Q*(C*(np.sqrt(eig)-sqrt(base[0])))) @ Q.T
            e,U = np.linalg.eigh(H+B)
            states[i] = U @ (np.exp(-1j*dt*e)*(U.conj().T @ states[i]))
        if (j+1) % (steps//4) == 0:
            out.append(np.vdot(*states).imag)
    return np.array(out)


if __name__ == "__main__":
    # Two pairs in order A1,B1,A2,B2 including equal-parity sectors.
    swap = np.eye(4)[[0,2,1,3]]
    parity = np.diag([1,1,-1,-1])
    S, P = np.kron(swap,swap), np.kron(parity,np.eye(4))
    M = .5j*(S @ P-P @ S)
    assert np.array_equal(M, np.kron(.5j*(swap @ parity-parity @ swap),swap))
    assert np.allclose(M,M.conj().T) and max(abs(np.linalg.eigvalsh(M))) <= 1+1e-12
    for angle in (-.7,0,.4):
        psi = (np.eye(16)[5]+np.exp(1j*angle)*np.eye(16)[10])/sqrt(2)
        assert abs(np.vdot(psi,M @ psi)-sin(angle)) < 1e-12
    print("Pair factorization, full-space contraction and phase sign passed.")
    target = np.array([predicted(a) for a in (.05,.1,.15,.2)])
    print("Endpoints 0.05, 0.10, 0.15, 0.20")
    print("Limiting Y", *(f"{v:.7f}" for v in target))
    print(f"Worst limiting probability shift over [0.05,0.20]: {target[0]/2:.7f}")
    for N in (16,64,256,1024):
        small = paired(N, 4, 64)
        big = paired(N, 6, 128)
        print(f"N={N:4d} mean Y={big.mean():.7f}, max error={max(abs(big-target)):.3g}, refinement={max(abs(small-big)):.3g}")
        assert max(abs(small-big)) < 5e-4
    assert max(abs(big-target)) < .001
    assert max(abs(paired(64, 4, 64, 0))) < 1e-12
    assert max(abs(paired(64, 4, 64, -1)+paired(64, 4, 64))) < 1e-10
    print("Equal couplings and reversed contrast passed.")
