"""Late-limit law and independent two-branch radial tests. Python + NumPy."""
import numpy as np
from math import sqrt, exp, sin, pi, fsum


def f(b, a):
    return sqrt(1+b*exp(2*a))


def shift(b, A, steps=4096):
    def rate(a):
        return 9*b*exp(-4*a)/f(b,a)
    return A/steps*fsum(rate((i+.5)*A/steps) for i in range(steps))


def radial(N, odd, A, dim, steps):
    # Exact lowest-weight ladder, truncated only for this diagnostic.
    C = 24*N**1.5
    b = (1+2*odd)/12
    k = np.arange(dim)
    pair = np.sqrt((k[:-1]+1)*(k[:-1]+6*N*b))
    upper = np.diag(pair, 1)
    B = 1j*(upper.T-upper)
    # Dilation frame q = exp(-a) Q. Generator includes + dilation.
    diag = b+k/(3*N)
    Z = np.diag(diag/2)+(upper+upper.T)/(12*N)
    z, V = np.linalg.eigh(Z)
    states = [np.eye(dim)[0].astype(complex) for _ in range(2)]
    for i in range(steps):
        a = A*(i+.5)/steps
        base = 1+diag*exp(2*a)
        zz = z*exp(2*a)
        d = (36/C)*exp(-6*a)
        val, Q = np.linalg.eigh(np.diag(base)-(V*(d*zz/(1+d*zz))) @ V.T)
        carrier = f(b,a)
        generators = (np.diag(C*(np.sqrt(base)-carrier)),
                      (Q*(C*(np.sqrt(val)-carrier))) @ Q.T)
        for j,H in enumerate(generators):
            e,R = np.linalg.eigh(H+B)
            states[j] = R @ (np.exp(-1j*A/steps*e)*(R.conj().T @ states[j]))
    return np.vdot(*states)


if __name__ == "__main__":
    for A in (1e-5,.1):
        delta = shift(.25,A)-shift(1/12,A)
        gamma = f(.25,A)-f(1/12,A)
        print(f"A={A:g} distance={abs(sin(delta/2)):.9g} first zero C*w={2*pi/gamma:.7f}")
        assert abs(delta-(shift(.25,A,8192)-shift(1/12,A,8192))) < 1e-9
        for k in (0,.5,1,1.5):
            s = np.mean(np.exp(2j*pi*k*(np.arange(4096)+.5)/4096))
            assert abs(abs(s)-abs(np.sinc(k))) < 1e-7
    for odd in (0,1):
        target = np.exp(1j*shift((1+2*odd)/12,.1))
        for N in (16,64,256,1024):
            a = radial(N, odd, .1, 12, 64)
            b = radial(N, odd, .1, 18, 128)
            assert abs(a-b) < 1e-5
            print(f"odd={odd} N={N:4} overlap error {abs(b-target):.3g}")
            if N == 1024:
                assert abs(b-target)<.001
