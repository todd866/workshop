"""Two-rotor roots and logical partial transpose. NumPy."""
from math import exp, sqrt
import numpy as np
from clock_swap import predicted


def paired(N, m, steps, contrast=.6):
    # Use a common parity basis after exchanging the second branch.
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
    # Apply two separate inverses, then average with squared-charge weights.
    spectra = [np.linalg.eigh(Z) for Z in (left,right)]
    states = [np.eye(m*m)[0].astype(complex) for _ in spectra]
    out = []
    dt = .2/steps
    for j in range(steps):
        u = (j+.5)*dt
        base = 1+exp(2*u)*diag
        d = 36*exp(-6*u)/C
        loss = []
        for z,V in spectra:
            y = d*exp(2*u)*z
            loss.append((V*(y/(1+y))) @ V.T)
        for i,t in enumerate((contrast,-contrast)):
            R = np.diag(base)-((1+t)*loss[0]+(1-t)*loss[1])/2
            eig,Q = np.linalg.eigh(R)
            H = (Q*(C*(np.sqrt(eig)-sqrt(base[0])))) @ Q.T
            e,U = np.linalg.eigh(H+B)
            states[i] = U @ (np.exp(-1j*dt*e)*(U.conj().T @ states[i]))
        if (j+1) % (steps//4) == 0:
            out.append(np.vdot(*states))
    return np.array(out)


X = np.array([[0,1],[1,0]])
Y = np.array([[0,-1j],[1j,0]])
Z = np.diag([1,-1])
op = 2*(9999*np.kron(X,X)+200*np.kron(Z,Y))/10001


def check(z):
    # Construct a purification directly from two unit environment vectors.
    l = np.array([1.,0.])
    h = np.array([z,np.sqrt(max(0.,1-abs(z)**2))])
    psi = np.stack([l,h,h,l])/2
    rho = psi @ psi.conj().T
    def neg(r):
        pt = r.reshape(2,2,2,2).transpose(2,1,0,3).reshape(4,4)
        return -np.minimum(0,np.linalg.eigvalsh(pt)).sum()
    classical = (rho+np.kron(Z,np.eye(2)) @ rho @ np.kron(Z,np.eye(2)))/2
    assert neg(classical) < 1e-10
    assert abs(neg(rho)-abs(z.imag)/2) < 1e-10
    assert abs(np.trace((classical-rho) @ np.kron(Z,Y))) < 1e-10
    assert abs(np.trace(classical @ op)) < 2
    score = np.trace(rho @ op).real
    assert abs(score-2*(9999+200*z.imag)/10001)<1e-10
    return score


if __name__ == "__main__":
    for j in range(21):
        for k in range(32):
            check(j/20*np.exp(2j*np.pi*k/32))
    print("672 complex overlaps and dephased controls passed.")
    target = np.array([predicted(a,.6) for a in (.05,.1,.15,.2)])
    for N in (16,64,256,1024):
        z = paired(N,6,128)
        err = max(abs(z-paired(N,4,64)))
        assert err < .0005
        scores = [check(v) for v in z]
        print(f"N={N:4d} minimum sampled CHSH={min(scores):.7f}, mixed negativity={abs(z.mean().imag)/2:.7f}, refinement={err:.3g}")
        assert check(z.mean()) > 2
    assert max(abs(z.imag-target))<.001
    assert max(abs(paired(64,4,64,0)-1)) < 1e-10
    print("Equal charges give zero entanglement in this preparation.")
