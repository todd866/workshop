"""Python 3.10+, assertions on. Keep clock_ray_gain.py alongside this file."""
from math import sqrt, gamma, pi, fsum, sin, cos, log1p
from random import Random
from clock_ray_gain import W, OM, K, P, G, poly

M = gamma(9/4)/(2*sqrt(pi)*gamma(11/4))
CRITICAL = (1-2**(-.75))/(2*(2**1.75-1))


def kicks(e, theta, deficit, sender, g, steps):
    # Seed at 0, pulse at sender. Local and relative contact forces are
    # integrated together using the retarded endpoint kernel from RayGain.
    h = 4/steps
    ts = [j*h-2 for j in range(steps+1)]
    kernel = [e*h*(j*h)*poly(G,e*(j*h)**2) for j in range(steps+1)]
    press, edge = [], []
    for i,t in enumerate(ts):
        ang = theta+OM*sqrt(e)*t
        u = cos(ang)
        free = (1-e*deficit)*t*t*poly(P[1:],e*t*t)-deficit
        local = sum(kernel[i-j]*p for j,p in enumerate(press))
        shared = sum(kernel[i-j]*p for j,p in enumerate(edge))
        near = free + (u if sender == 0 else 0) - local - shared
        far = (u if sender == 1 else 0) + shared
        press.append(max(near,0))
        edge.append(g*max(near-far,0))
    assert max(press[:2]+press[-2:]+edge[:2]+edge[-2:]) == 0
    def integrate(f):
        a = [theta+OM*sqrt(e)*t for t in ts]
        return (W/OM)*h*complex(-fsum(sin(q)*x for q,x in zip(a,f)),
                                  fsum(cos(q)*x for q,x in zip(a,f)))
    f,gk = integrate(press),integrate(edge)
    return (-f-gk,gk) if sender == 0 else (gk,-f-gk)


def angular_check():
    # Average the actual small-contact equation on a tensor grid.
    # Deficits in [0,1] suffice here since the seeded difference has norm 1.
    for n,m,steps in [(16,8,48),(32,16,80)]:
        x,y = 0j,0j
        for j in range(n):
            theta = 2*pi*(j+.5)/n
            for k in range(m):
                for s in (0,1):
                    a,b = kicks(1e-6,theta,(k+.5)/m,s,1.,steps)
                    x += a
                    y += b
        norm = 2*n*m*K*.4*M
        x /= norm
        y /= norm
        print(f"{2*n*m} contact solves, normalised drift {x:.7f} {y:.7f}")
        assert abs(x+1.5j)<.01 and abs(y-1j)<.01
    assert abs(x+1.5j)<.003 and abs(y-1j)<.003


def power(z):
    return z*abs(z)**1.5


def flow(u,edges,lam):
    v = [-1j*lam*power(x) for x in u]
    for a,b in edges:
        t = 1j*power(u[a]-u[b])
        v[a] -= t
        v[b] += t
    return v


def energy(u,edges,lam):
    return sum(abs(u[a]-u[b])**3.5 for a,b in edges)+lam*sum(abs(z)**3.5 for z in u)


def trajectory(n,edges,g,t,steps):
    lam = .5/g
    h = t/steps
    u = [1+0j]+[0j]*(n-1)
    H = energy(u,edges,lam)
    def add(v,s):
        return [x+s*y for x,y in zip(u,v)]
    yield u
    for _ in range(steps):
        a = flow(u,edges,lam)
        b = flow(add(a,h/2),edges,lam)
        c = flow(add(b,h/2),edges,lam)
        d = flow(add(c,h),edges,lam)
        u = [x+h*(p+2*q+2*r+s)/6 for x,p,q,r,s in zip(u,a,b,c,d)]
        assert abs(sum(abs(x)**2 for x in u)-1) < 2e-9
        assert abs(energy(u,edges,lam)-H) < 2e-8
        yield u


def swap_time(g,n):
    # x=cos^2(t), integrate dx/|x'| at fixed energy on the transfer branch.
    terms = []
    for j in range(n):
        t = pi*(j+.5)/(2*n)
        x,y = cos(t)**2,sin(t)**2
        D = (1+.5/g*(1-x**1.75-y**1.75))**(4/7)
        terms.append(1/(D**.75*sqrt(1-(D-1)**2/(4*x*y))))
    return pi*fsum(terms)/(2*n)


def stochastic(seed,amp,until):
    # Leading impulse law only. Skip zero updates by exact geometric thinning.
    # While norm < 1.4 all possible projections are below 3.
    rng = Random(seed)
    u = [1+0j,0j]
    scale = K*.4*M*amp**1.5
    horizon = int(until/scale)
    n = 0
    hits = 0
    while True:
        n += 1+int(log1p(-rng.random())/log1p(-3*amp))
        if n > horizon:
            break
        i = rng.getrandbits(1)
        j = 1-i
        h = 3*rng.random()
        theta = 2*pi*rng.random()
        v = complex(cos(theta),sin(theta))
        a = (u[i]*v.conjugate()).real
        d = ((u[i]-u[j])*v.conjugate()).real
        if max(a,d)<=h:
            continue
        hits += 1
        impulse = -1j*v*K*sqrt(amp)
        bond = impulse*max(0,d-h)**1.5
        u[i] += bond+impulse*max(0,a-h)**1.5
        u[j] -= bond
        assert sum(abs(z)**2 for z in u)<1.4**2
    print(f"seed {seed}, {horizon} trials, {hits} active, receiver fraction "
          f"{abs(u[1])**2/sum(abs(z)**2 for z in u):.6f}")
    return abs(u[1])**2/sum(abs(z)**2 for z in u)


def main():
    print(f"threshold {CRITICAL:.12f}, angular moment {M:.10f}, rate {K*.4*M:.10f}")
    angular_check()
    for g in (.05,.085,.086,.1,1.):
        peak = max(abs(u[1])**2 for u in trajectory(2,[(0,1)],g,5,20000))
        print(f"g={g:.3f}, max receiver share by time 5 = {peak:.9f}")
        assert (peak < .5) if g < CRITICAL else (peak>.99999)
        if g>CRITICAL:
            t = swap_time(g,8192)
            assert abs(t-swap_time(g,4096))<1e-7
            sub = list(trajectory(2,[(0,1)],g,t,12000))
            assert abs(abs(sub[6000][0])**2-.5)<1e-7
            assert abs(sub[-1][0])<1e-7
            print(f"  swap at {t:.8f}")
    for n,edges,mult in [(3,[(0,1),(1,2)],1),
                         (4,[(0,1),(0,2),(1,3),(2,3)],2)]:
        for t in (.001,.002):
            u = list(trajectory(n,edges,1,t,500))[-1]
            assert abs(u[1]/t-1j)<.01
            assert abs(u[-1]/(t**3.5)*3.5/mult+1)<.02
            print(f"{n} pairs, t={t}, second hop / t^3.5 = {u[-1]/t**3.5:.8f}")
    for seed in (4,9,16):
        share = stochastic(seed,.001,swap_time(1.,8192))
        assert share > .8
    print("All checks passed")


if __name__ == "__main__":
    main()
