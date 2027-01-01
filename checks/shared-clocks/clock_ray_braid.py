"""Full rotor ODE after outgoing-wave elimination. Python 3.10+, assertions on."""
from math import cos, sin, pi, sqrt, hypot
from random import Random


def coordinates(q,n):
    rows = []
    for r in range(3):
        a = 2*r*n
        prev = 0.
        for j in range(n):
            p = q[a+n+j]
            rows.append(p-prev-(-1)**j*q[a+j])
            prev = p
        rows.append(prev)
    return rows


def transpose(f,n):
    out = []
    for r in range(3):
        k = r*(n+1)
        out.extend(-(-1)**j*f[k+j] for j in range(n))
        out.extend(f[k+j]-f[k+j+1] for j in range(n-1))
        out.append(f[k+n-1]+f[k+n])
    return out


def run(n,seed,sign,noise=0.,load=True,drag=True,h=.04,T=64):
    rng = Random(1024+seed)
    q,base = [],[]
    for r in range(3):
        target = (0 if sign==1 else pi) if r==seed else pi/2
        for out,angle in ((q,target),(base,0)):
            partial = 0.
            path = []
            for j in range(n):
                t = (rng.uniform(-2,2) if j<n-1 else (-1)**j*(angle-partial))
                out.append(t)
                partial += (-1)**j*t
                path.append(partial)
            out.extend(path)
    assert max(map(abs,coordinates(base,n)))<1e-11
    assert len({round(base[i],9) for i in range(6*n) if i%(2*n)<n})==3*n
    q = [x+noise*rng.uniform(-1,1) for x in q]
    v = [x+noise*y for x,y in zip(base,transpose(
        [rng.uniform(-1,1) for _ in range(3*(n+1))],n))]
    m = len(q)

    def deriv(y):
        pos,vel = y[:m],y[m:2*m]
        a,b = coordinates(pos,n),coordinates(vel,n)
        slider = sum(cos(x) for x in a[n::n+1])/3 if load else 0.
        f = [sin(x)*(.75*slider if j%(n+1)==n else 1)+(w if drag else 0.)
             for j,(x,w) in enumerate(zip(a,b))]
        return vel+[-x for x in transpose(f,n)]+[sum(w*w for w in b) if drag else 0.]

    def energy(y):
        a = coordinates(y[:m],n)
        S = sum(cos(x) for x in a[n::n+1])
        potential = sum(1-cos(x) for j,x in enumerate(a) if j%(n+1)!=n)
        return (potential + ((9-S*S)/8 if load else 0.) +
                .5*sum((v-w)**2 for v,w in zip(y[m:2*m],base)))

    y = q+v+[0.]
    def shift(z,a):
        return [x+a*t for x,t in zip(y,z)]
    E = energy(y)
    err = 0.
    for step in range(round(T/h)):
        a = deriv(y)
        b = deriv(shift(a,h/2))
        c = deriv(shift(b,h/2))
        d = deriv(shift(c,h))
        y = [x+h*(i+2*j+2*k+l)/6 for x,i,j,k,l in zip(y,a,b,c,d)]
        if step%25==0:
            err = max(err,abs(energy(y)+y[-1]-E))
    err = max(err,abs(energy(y)+y[-1]-E))
    assert err < 2e-6
    phases = [sum((-1)**j*y[2*n*r+j] for j in range(n)) for r in range(3)]
    discrepancy = max(hypot(cos(x)-sign,sin(x)) for x in phases)
    if load and drag:
        assert discrepancy < 1e-4 and energy(y)<1e-8
        assert max(abs(a-b) for a,b in zip(y[m:2*m],base)) < 1e-4
    if not drag:
        assert abs(y[-1])<1e-12 and energy(y)>.99
    if not load:
        assert discrepancy>1
    return discrepancy,energy(y),y[-1],err


if __name__ == "__main__":
    for n in (4,8,16):
        results = [run(n,r,s,e) for r in range(3) for s in (-1,1) for e in (0.,.01)]
        print(f"{n} rotors per row, 12 trials, max sign error {max(x[0] for x in results):.3g}, "
              f"max ledger error {max(x[3] for x in results):.3g}",flush=True)
    print("Half step",run(8,1,1,h=.02))
    print("No slider coupling",run(8,1,1,load=False))
    print("No radiation",run(8,1,1,drag=False))
