"""Numerical checks for CLOCK_SHELL.md. Python 3, NumPy, no data files."""
from math import log, sqrt, pi, exp, erf, expm1
import numpy as np

nodes, weights = np.polynomial.legendre.leggauss(24)


def variance(L, centre=1.):
    """Annulus centre +/- exp(-L). Evaluate K,E using tan(theta)=sinh(t).
    Work in logs so the radius difference may be smaller than machine epsilon.
    """
    h = exp(-L)
    b = centre+h
    lk = log(4*centre)-L-2*log(b)  # log of the squared complementary modulus
    end = int(max(0, -lk/2))+42
    t = np.arange(end)[:, None]+(nodes+1)/2
    ls = t + np.log(-np.expm1(-2*t))-log(2)
    lc = t + np.log1p(np.exp(-2*t))-log(2)
    u = .5*np.logaddexp(0,lk+2*ls)
    K = (np.exp(-u) @ weights).sum()/2
    E = (np.exp(u-2*lc) @ weights).sum()/2
    D = b*b*E/K-2*centre*h
    return 1/(4*pi*pi*D)


def potential_error(a, b):
    # Independent determination of lambda below the cut. Then integrate the
    # logarithmic potential directly using cubic maps on each side of the pole.
    x, w = np.polynomial.legendre.leggauss(72)
    v, w = (1+x)/2, w/2
    t = v*pi/2
    z = a*a*np.sin(t)**2
    u = w/np.sqrt(b*b-z)
    lam = (u @ z)/u.sum()
    D = (a*a+b*b)/2-lam
    V = 1/(4*pi*pi*D)
    assert abs(variance(-log((b-a)/2),(b+a)/2)/V-1) < 5e-10
    diffs = []
    for fraction in (.01,.07,.27,.5,.73,.91,.99):
        r = a+fraction*(b-a)
        pole = np.arcsin(sqrt((r*r-a*a)/(b*b-a*a)))
        val = 0.
        for side in (0., pi/2):
            t = pole+(side-pole)*v**3
            ds = (b*b-a*a)*np.sin(t+pole)*np.sin(t-pole)
            s = np.sqrt(r*r+ds)
            # |s-r|=|ds|/(s+r) eliminates subtractive cancellation.
            val += (3*abs(side-pole)*w*v**2) @ (
                (s*s-lam)/s*np.log((r+s)**2/abs(ds)))
        diffs.append(abs(val/(pi*r)-1))
    return max(diffs)


def piecewise(h, n):
    # Minimise variance directly among piecewise-constant weights of
    # Q(s)=s*average(phi). Integrate the logarithmic diagonal exactly.
    ds = 2*h/n
    c = 1-h+ds*(np.arange(n)+.5)
    def primitive(x):
        return .5*x*x*np.log(np.where(x==0,1,np.abs(x)))-.75*x*x
    k = np.arange(n,dtype=float)
    singular = log(ds)+primitive(k+1)+primitive(k-1)-2*primitive(k)
    # Smooth log(r+s) averages by a Gauss rule, then form the Toeplitz
    # and Hankel pieces without singular collocation.
    u,w = np.polynomial.legendre.leggauss(8)
    sums = 2*(1-h)+ds*(np.arange(2*n-1)+1)
    smooth = (np.log(sums[:,None,None]+ds*(u[:,None]+u[None,:])/2) @ w) @ w/4
    ix = np.arange(n)
    K = smooth[ix[:,None]+ix]-singular[abs(ix[:,None]-ix)]
    wopt = np.linalg.solve(K,c)
    return 1/(8*pi*pi*(c @ wopt))


def success(L,A):
    h = exp(-L)
    V = variance(L)
    wide = variance(L-log(3))
    ext = variance(L+log(2),1+2.5*h)
    igap = 1/wide - 1/ext
    assert igap > 0
    if L >= 6:
        assert igap <= 160*pi*pi/(L-3)**2
    lo = .5*(1+erf(A/sqrt(2*V)))
    hi = .5*(1+erf(A/sqrt(2*ext))+sqrt(-expm1(-A*A*igap)))
    f = exp(-A*A/(2*V))
    hi = min(hi,.5*(1+sqrt(1-f*f)))
    assert .5 <= lo <= hi <= 1
    return V,f,lo,hi


if __name__ == "__main__":
    print("h      max potential error    piecewise excess variance at 32,128,512 cells")
    for h in (.7,.25,.05,.01,.001):
        err = potential_error(1-h,1+h)
        v = variance(-log(h))
        diff = [piecewise(h,n)/v-1 for n in (32,128,512)]
        print(f"{h:.3f}   {err:.3g}                ", *(f"{d:.6g}" for d in diff))
        assert err < 1e-8 and 0 < diff[2] < diff[1] < diff[0]
    A = .05
    print("L=log(1/h)  8pi^2 V - L    root affinity    sign success lower / upper    A^2 for 90% via Y")
    for L in (4,10,20,50,100,300,1000):
        v,f,lo,hi = success(L,A)
        print(f"{L:4d}         {8*pi*pi*v-L:.8f}     {f:.8f}        {lo:.8f} / {hi:.8f}        {v*1.2815515655446004**2:.8f}")
        assert L-log(2) < 8*pi*pi*v <= L+1.53
        if L >= 20:
            assert abs(8*pi*pi*v-L-log(4)) < 1e-8
    for alpha in (.01,.1,.25):
        v,f,lo,hi = success(1000,alpha*sqrt(1000))
        target = .5*(1+erf(2*pi*alpha))
        assert abs(target-lo) < .001 and hi-lo < .04


    # Independent discrete control. Equal-weight Fibonacci directions,
    # comoving time separation q=1/(e sqrt(N)), proper smear 1/32.
    # For two disjoint balls the covariance is squeezed by inverse squares
    # at the extremal distances. A tighter bound uses the positive series
    # atanh(x)/x for the angular average of their relative displacement.
    print("N     diagonal in 8pi^2 units   cross term minus log(1/q), bounds")
    for n in (128,512,2048,8192):
        k = np.arange(n)+.5
        z = 1-2*k/n
        theta = pi*(3-sqrt(5))*k
        r = np.sqrt(1-z*z)
        X = np.stack((r*np.cos(theta),r*np.sin(theta),z),1)
        q = exp(-1)/sqrt(n)
        rad = q/32
        low = high = 0.
        for i in range(0,n,128):
            d2 = 2-2*(X[i:i+128] @ X.T)
            d2[np.arange(128),i+np.arange(128)] = np.inf
            assert d2.min() > (2*rad)**2
            # For 0<=x<=2 rad/d, 1<=atanh(x)/x<=1+x²/(3(1-x²)).
            x2 = (2*rad)**2/d2
            low += np.sum(1/d2)
            high += np.sum((1+x2/(3*(1-x2)))/d2)
        lo = 2*low/n**2-log(1/q)
        hi = 2*high/n**2-log(1/q)
        diag = 9/(2*n*rad**2)
        print(f"{n:4d}     {diag:.4f}                [{lo:.6f}, {hi:.6f}]")
        assert -3 < lo <= hi < 1 and hi-lo < .002
