"""Numerical controls for CLOCK_MONITOR.md, requiring Python 3 and NumPy."""
from math import sqrt, exp, log, log1p, expm1, cos, sin, atan2
import numpy as np

J = np.array([[0., 1.], [-1., 0.]])


def mode(delta, u):
    # Fundamental row taking (chi(0),chi'(0)) to chi(u).
    z = .25-delta
    if z > 0:
        k = sqrt(z)
        b = exp((k-.5)*u)
        G = -b*expm1(-2*k*u)/(2*k)
        return np.array([b+(.5-k)*G, G])
    if z == 0:
        return exp(-u/2)*np.array([1+u/2, u])
    k = sqrt(-z)
    G = sin(k*u)/k
    return exp(-u/2)*np.array([cos(k*u)+G/2, G])


def shell(d, u):
    # W*exp(-(d-1)u) via odd binomial terms. No subtraction of large powers.
    from math import comb
    return 2*sum(comb(d,j)*exp(-(j-1)*u) for j in range(1,d+1,2))


def layer(d, mass2, n, strength=.05):
    delta = mass2-(d*d-1)/4
    a = shell(d,n)
    v = sqrt(strength*a)*mode(delta,n)
    return v, exp(-(d-1)*n)/a


def update(S, v, r=1.):
    w, b = S @ v, J @ v
    D = 1+2*r*(v @ w)
    return S-(2*r/D)*np.outer(w,w)+.5*np.outer(b,b), -.5*log(D)


def path(d, mass2, count, monitor):
    S, G = .5*np.eye(2), np.zeros((2,2))
    lp = 0.
    for n in range(count):
        v, tip = layer(d,mass2,n)
        r = tip if monitor == 'tip' else monitor
        S, inc = update(S,v,r)
        lp += inc
        G += r*np.outer(v,v)
        assert np.linalg.eigvalsh(S)[0] > 0
        assert np.linalg.det(S) >= .25-1e-6
        if r == 1:
            assert abs(np.linalg.det(S)-.25) < 1e-6
        # Uniform trace estimate and the sharper vacuum determinant comparison.
        assert lp <= -.5*np.linalg.slogdet(np.eye(2)+G)[1]+1e-7
        if monitor != 'tip':
            assert lp <= -.5*r*log1p(np.trace(G)/(2*r))+1e-8
    return exp(lp), G


def fock_null(dim, xs, weights, v):
    # Full oscillator wavefunctions, projected after each multiplication.
    # Quadrature rotation is diagonal in the Hermite basis.
    basis = np.ones((dim,len(xs)))
    basis[1] = sqrt(2)*xs
    for n in range(2,dim):
        basis[n] = sqrt(2/n)*xs*basis[n-1]-sqrt((n-1)/n)*basis[n-2]
    theta = atan2(v[1],v[0])
    rot = np.exp(1j*np.arange(dim)*theta)
    w = weights/np.sqrt(np.pi)*np.exp(-.5*(v @ v)*xs**2)
    return rot[:,None]*((basis*w) @ basis.T)*rot.conj()[None,:]


def fock_test():
    xs, weights = np.polynomial.hermite.hermgauss(154)
    errors = []
    for dim in (28,56):
        worst = 0.
        for d, mass2 in ((2,2.),(3,2.),(3,2.25),(3,3.),(4,3.75)):
            S = .5*np.eye(2)
            lp = 0.
            M = np.eye(dim)
            for n in range(7):
                v,_ = layer(d,mass2,n,strength=.017)
                S, inc = update(S,v)
                lp += inc
                M = fock_null(dim,xs,weights,v) @ M
                worst = max(worst, abs(np.linalg.norm(M[:,0])**2-exp(lp)))
        errors.append(worst)
    assert errors[-1]<1e-10
    print("Hermite projection vs covariance: 70 steps, final cutoff gap < 1e-10")


def order_test():
    xs, weights = np.polynomial.hermite.hermgauss(226)
    A = fock_null(112, xs, weights, np.array([1.,0.]))
    B = fock_null(112, xs, weights, np.array([0.,2.]))
    p = np.linalg.norm(B @ A[:,0])**2
    q = np.linalg.norm(A @ B[:,0])**2
    assert max(abs(p-1/sqrt(18)),abs(q-1/sqrt(30)))<1e-10
    assert np.max(np.abs(A-A.conj().T))<1e-12
    print(f"Vacuum pair, Q then 2P: {p:.9f}, reversed: {q:.9f}")


def random_tests():
    rng = np.random.default_rng(4056)
    for _ in range(160):
        t = rng.uniform(.5,12.)
        S = t*np.eye(2)
        lp = 0.
        G = np.zeros_like(S)
        for _ in range(20):
            v = rng.normal(size=2)
            r = rng.uniform(.001,1.)
            S, inc = update(S,v,r)
            lp += inc
            G += r*np.outer(v,v)
            ref = np.linalg.inv(np.eye(2)/t+2*G)
            assert np.linalg.eigvalsh(S-ref)[0] > -1e-10
            assert np.linalg.det(S) >= .25-1e-10
            assert lp <= -.5*np.linalg.slogdet(np.eye(2)+2*t*G)[1]+1e-10
            assert exp(2*lp)*(t*t-.25)*4*np.linalg.det(G) <= 1+1e-10
    print("Partial monitoring, random quadratures and thermal bounds: 3200 steps")


def history_test():
    # An independent scalar recurrence from signed areas in the initial phase plane.
    for d, M, count in [(3,2.,512), (3,3.,128), (4,3.75,64), (4,3.,9)]:
        rows = np.stack([layer(d,M,j)[0] for j in range(count)])
        T = np.ones(count+1)
        for n, v in enumerate(rows):
            det = rows[:n,0]*v[1] - rows[:n,1]*v[0]
            T[n+1] = T[n] + v @ v + (T[:n]+T[1:n+1]) @ (det*det)
        direct = path(d,M,count,1.)[0]
        assert abs(direct*sqrt(T[-1])-1)<2e-8
    print("Weighted variance vs two-direction recurrence: 4 histories")
    a = path(3,2.,2048,1.)[0]
    reset = -.5*sum(log1p(v @ v) for v in
                     (layer(3,2.,n)[0] for n in range(2048)))
    print(f"Critical 2048 layers: shared P={a:.7f}, fresh log10 P={reset/log(10):.4f}")


def report():
    print("d=3, M=2 (critical), g=0.05, initial vacuum")
    print("layers   tip        1/8 shell  full shell   full*sqrt(N)   uniform upper")
    for N in (8,32,128,512,2048):
        p, G = path(3,2.,N,1.)
        cap = path(3,2.,N,1/8)[0]
        tip = path(3,2.,N,'tip')[0]
        print(f"{N:5d}    {tip:.7f}  {cap:.7f}  {p:.7f}    {p*sqrt(N):.7f}"
              f"       {min(1, .5/sqrt(np.linalg.det(G))):.7f}")
    print("3D, M=3, 64 and 256 layers, full shell")
    ps = [path(3,3.,n,1.)[0] for n in (64,256)]
    assert abs(ps[0]-ps[1])<1e-10
    print(f"{ps[0]:.8f}  {ps[1]:.8f}")
    print("4D, same M=3, uniform upper via first Gram row only")
    for N in (8,16,32):
        a = layer(4,3.,0)[0][0]
        area2 = a*a*sum(layer(4,3.,i)[0][1]**2 for i in range(1,N))
        print(f"{N:3d}   {min(1,.5/sqrt(area2)):.8g}")


if __name__ == "__main__":
    fock_test()
    order_test()
    random_tests()
    history_test()
    report()
