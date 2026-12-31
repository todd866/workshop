"""Finite controls for open channels. None extrapolates an NS exponent."""
import numpy as np
from scipy.integrate import solve_ivp


J = np.array([[0., -1.], [1., 0.]])


def geometry():
    # Coordinates are phases on the small torus. Include a stationary
    # critical curve in the r=0 profile and near-merging branches.
    x = np.arange(256)*(2*np.pi/256)
    sx, sy = np.sin(x)[:, None], np.sin(x)[None, :]
    cx, cy = np.cos(x)[:, None], np.cos(x)[None, :]
    worst = 0.
    for r in (0., .00001, .35, .9, .99999, 1.):
        H = sx+r*sy
        speed2 = cx**2+(r*cy)**2
        dist = np.minimum.reduce([abs(H-a-r*b) for a in (-1, 1) for b in (-1, 1)])
        assert np.all(dist**2 <= 4*speed2+1e-14)
        for h in (.002, .008, .032, .128):
            ratio = np.mean(dist <= 2*h)/np.sqrt(h)
            worst = max(worst, ratio)
            assert ratio < 8
    print(f"geometry checks={6*256**2} max sampled bad fraction/sqrt(h)={worst:.4g}")


def deformation(K, r):
    # Simultaneously solve the phase and physical variational equations
    # for the inviscid map, then compare without differentiating samples.
    n = max(np.linalg.norm(row) for row in K)
    omega = np.linalg.det(K)/n
    amp = np.array([1., r])
    start = np.array([.17, .33])
    H = amp @ np.sin(start)
    margin = min(abs(H-a-r*b) for a in (-1, 1) for b in (-1, 1))
    assert margin > .01

    def rhs(t, state):
        q = state[:2]
        P, Z = state[2:].reshape(2, 2, 2)
        D = np.diag(-amp*np.sin(q))
        p = omega*J @ (amp*np.cos(q))
        dP = omega*J @ D @ P
        dZ = (J @ K.T/n) @ D @ (K @ Z)
        return np.r_[p, dP.ravel(), dZ.ravel()]

    init = np.r_[start, np.eye(2).ravel(), np.eye(2).ravel()]
    sol = solve_ivp(rhs, (0, .7), init, rtol=2e-11, atol=1e-13, method='DOP853')
    assert sol.success
    q = sol.y[:2, -1]
    P, Z = sol.y[2:, -1].reshape(2, 2, 2)
    predicted = np.linalg.solve(K, (P-np.eye(2)) @ K)
    err = np.linalg.norm(Z-np.eye(2)-predicted)/max(np.linalg.norm(Z), 1.)
    assert abs(amp @ np.sin(q)-H) < 1e-8
    assert abs(np.linalg.det(P)-1) < 1e-8 and err < 1e-8
    print(f"n={n:.6g} rate={omega:.5g} r={r:.5g} "
          f"norm(D-I)/n={np.linalg.norm(Z-np.eye(2))/n:.6g} conjugacy={err:.2g}")


def channels(n, steps, reps=1024):
    # Same arrival point on an open streamline, two Brownian histories.
    # This conditional example is separate from the spatial RMS argument.
    rng = np.random.default_rng(108+n+steps)
    x, y = np.zeros((2, 2, reps))
    dt = 1/steps
    nu = n**-6
    scale = np.sqrt(nu*dt)
    r = .35
    for i in range(steps):
        A = .65*np.exp(-nu*n*n*(1-(i+.5)*dt))
        x += scale*rng.standard_normal(x.shape)
        y += scale*rng.standard_normal(y.shape)
        x += .5*dt*A*np.cos(n*y)
        y -= dt*A*r*np.cos(n*x)
        x += .5*dt*A*np.cos(n*y)
        x += scale*rng.standard_normal(x.shape)
        y += scale*rng.standard_normal(y.shape)
    travel = np.sqrt(np.mean(x*x+y*y))
    spread = np.sqrt(np.mean((x[0]-x[1])**2+(y[0]-y[1])**2))
    print(f"n={n} steps={steps} conditional travel={travel:.7g} pair spread={spread:.7g}")
    assert travel > .58
    return travel, spread


def transport(K, r, radius):
    # Vertical forcing exp(i*x) at unit strength in an exact, decaying
    # horizontal solution. Index i,j stands for (1,0)+i*K[0]+j*K[1].
    nu = 1/32768
    q = np.linalg.norm(K[0])
    assert np.linalg.norm(K[1]) == q and np.linalg.det(K) != 0
    axes = np.arange(-radius, radius+1)
    i, j = np.meshgrid(axes, axes, indexing='ij')
    p = np.stack((i, j), axis=-1) @ K+np.array([1., 0.])
    src = (i == 0) & (j == 0)
    # Derivative multiplier may be evaluated at the destination
    # because each wave's polarization is perpendicular to its vector.
    x, y = np.moveaxis(p @ J @ K.T/q, -1, 0)
    loss = nu*np.sum(p**2, axis=-1)

    def rhs(t, state):
        W = state[:-2].reshape(src.shape)
        a = .55*np.exp(-nu*q*q*t)
        Z = np.pad(W, 1)
        adv = .5j*a*(x*(Z[2:, 1:-1]+Z[:-2, 1:-1])+
                     r*y*(Z[1:-1, 2:]+Z[1:-1, :-2]))
        rate = src-adv-loss*W
        heat = (loss*abs(W)**2).sum()
        return np.r_[rate.ravel(), heat, W[radius, radius].real]

    sol = solve_ivp(rhs, (0, .6), np.zeros(src.size+2, complex),
                    method='DOP853', rtol=2e-10, atol=2e-13)
    assert sol.success
    end = sol.y[:, -1]
    heat, work = end[-2:].real
    assert abs(.5*np.vdot(end[:-2], end[:-2]).real+heat-work) < 1e-10
    return heat


def powers():
    for m in (1.1, 2., 4.):
        T = m**21
        R = T**4
        h = m**-4
        assert abs(m*h**.25-1) < 1e-10
        assert abs(m*(m**4*h**-4/T)-1) < 1e-10
        assert abs(T**3*m**(-.5)/R**(125/168)-1) < 1e-10


def alias_controls():
    # Compare exact cyclic reports with pairwise independent digits
    # whose third coordinate is determined by the first two.
    for s in (2, 4, 8):
        k = s**3
        t = np.arange(k)
        x, y = t % s, (t//s) % s
        for cyclic in (True, False):
            phases = (t/k, s*t/k, s*s*t/k) if cyclic else (x/s, y/s, ((x+y) % s)/s)
            u, v, w = [np.exp(2j*np.pi*np.outer(z, np.arange(s))) for z in phases]
            for a, b in ((u, v), (v, w), (w, u)):
                pair = (a[:, :, None]*b[:, None, :]).reshape(k, s*s)
                assert np.max(abs(pair.conj().T @ pair/k-np.eye(s*s))) < 1e-10
            rows = np.einsum("ni,nj,nl->nijl", u, v, w).reshape(k, k)
            defect = (abs(rows.T @ rows.conj()/k-np.eye(k))**2).sum()/k
            assert abs(defect-(0 if cyclic else s-1)) < 1e-10
            if s <= 4:
                edges = [a[:, :, None]*b[:, None, :].conj()
                         for a, b in ((u, v), (v, w), (w, u))]
                tensor = np.einsum("tij,tvw,tlu->ijvwlu", *edges)/k
                eye = np.eye(s)
                ideal = np.einsum("iu,jv,wl->ijvwlu", eye, eye, eye)
                assert abs(np.sum(abs(tensor-ideal)**2)/k-defect) < 1e-10
            print(f"s={s} cyclic={cyclic} joint leakage={defect:.6g}")


if __name__ == "__main__":
    geometry()
    powers()
    for K in (np.array([[3., 4.], [-4., 3.]]), np.array([[1., 12.], [-1., 12.]]),
              np.array([[1., 4096.], [-1., 4096.]])):
        for r in (.35, .9999, 1.):
            deformation(K, r)
            if np.linalg.norm(K[0]) < 20:
                a, b = [transport(K, r, radius) for radius in (12, 20)]
                print(f"spectral heat={b:.9g} radius change={abs(a-b):.2g}")
                assert abs(a-b) < 2e-9
    previous = 1.
    for n in (4, 8, 16, 32):
        a, b = [channels(n, step) for step in (128, 256)]
        assert abs(a[0]-b[0]) < .004 and b[1] < previous
        previous = b[1]
    alias_controls()
