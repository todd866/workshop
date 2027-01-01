"""Small N noncommuting control for CLOCK_UNCUT. Requires numpy."""
import numpy as np


def branch(J, parity, steps, active):
    # N=2 illustrative model, not the late torus parameters.
    n = np.arange(parity, J+1, 2, dtype=float)
    b = np.sqrt((n[:-1]+1)*(n[:-1]+2))
    h = np.diag(2*n+1)
    off = np.diag(b, 1)+np.diag(b, -1)
    ident = np.eye(len(n))
    def lift(x):
        return np.kron(x, ident)+np.kron(ident, x)
    U, W0 = 3*lift(h-off), 3*lift(h+off)
    I = np.eye(len(U))
    C, step = 8., .18/steps
    w, S = np.linalg.eigh(W0)
    psi = I[0].astype(complex)
    for j in range(steps):
        a = (j+.5)*step
        W = np.exp(4*a)*w
        d = active*.45*np.exp(-6*a)
        R = U+(S*(W+C*C/(1+d*W/(C*C)))) @ S.T
        eig, V = np.linalg.eigh(R)
        psi = V @ (np.exp(-1j*step*np.sqrt(eig))*(V.T @ psi))
    assert abs(np.linalg.norm(psi)-1) < 1e-11
    return psi


def readout(J, steps):
    z = [np.vdot(branch(J, p, steps, True), branch(J, p, steps, False))
         for p in (0, 1)]
    # Coupled state projected on bare evolved branch basis.
    amp = np.conjugate(z)/np.sqrt(2)
    Y = np.array([[0, -1j], [1j, 0]])
    rho = np.outer(amp, amp.conjugate())
    assert np.trace(Y @ np.diag(np.diag(rho))) == 0
    shift = np.trace(Y @ rho).real/2
    assert abs(2*shift-(z[0]*z[1].conjugate()).imag) < 1e-13
    return shift


if __name__ == "__main__":
    last = None
    for J in (1,3,5,7,9,11):
        a, b = (readout(J, steps) for steps in (64,128))
        assert b > 0 and abs(a-b) < 1e-6
        print(f"J={J:2d} probability shift {b:.8f}")
        if J == 11:
            assert abs(b-last) < 1e-7
        last = b
