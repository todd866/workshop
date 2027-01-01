"""Floating point estimate of the limiting fixation curve. Standard library only."""
from itertools import combinations_with_replacement, product
from decimal import Decimal as D, localcontext
from math import comb
from statistics import NormalDist

from verify_transfer_horizon import events
from verify_transfer_instability import swap

I = range(6)
pairs = list(combinations_with_replacement(I,2))
def key(i,j):
    return min(i,j),max(i,j)


def outcomes(pair,d):
    i,j = pair
    for w,a,b,k,l in events[i%3,j%3]:
        n = (max(0,a-4) if i < 3 else 0)+(max(0,b-4) if j < 3 else 0)
        for c in range(n+1):
            t = D(a+b)/2-D(c)/9
            r = ((D(a)/2 if i < 3 else 0)+(D(b)/2 if j < 3 else 0)-D(c)/9)
            for f,g in product((0,1),repeat=2):
                prob = D(w.numerator)/w.denominator*comb(n,c)*7**(n-c)/8**n*d**(f+g)*(1-d)**(2-f-g)
                alive = [u for u,z in ((i//3*3+k,f),(j//3*3+l,g)) if not z]
                held = key(*alive) if c and len(alive)==2 else None
                yield prob,held,([] if held else alive),D(f+g)/2,r/2,t/2


def mean(rows):
    K,L = dict.fromkeys(pairs,D(0)),[D(0)]*6
    A = T = D(0)
    for w,h,l,_,a,t in rows:
        if h is not None:
            K[h] += w
        for i in l:
            L[i] += w/2
        A += w*a
        T += w*t
    return K,L,A,T


def estimate(d):
    rows = {s:list(outcomes(s,d)) for s in pairs}
    assert all(abs(sum(row[0] for row in r)-1)<D("1e-13") for r in rows.values())
    M = {s:mean(rows[s]) for s in pairs}
    def step(P,x=None):
        A,T = [sum(P[s]*M[s][j] for s in pairs) for j in (2,3)]
        p = A/T if x is None else x
        L = [sum(P[s]*M[s][1][i] for s in pairs) for i in I]
        L[0] += d*p
        L[3] += d*(1-p)
        mass = sum(L)
        Q = {(i,j):sum(P[s]*M[s][0][i,j] for s in pairs)+
             (1 if i==j else 2)*L[i]*L[j]/mass for i,j in pairs}
        return Q,A/T,[l/mass for l in L],mass,T
    lo,hi = map(D,("0.0183","0.0186") if d < D(".005") else (".8646",".8649"))
    for _ in range(54):
        x = (lo+hi)/2
        P = dict.fromkeys(pairs,D(0))
        P[0,0],P[3,3] = x,1-x
        for _ in range(55):
            P = step(P,x)[0]
            total = sum(P.values())
            P = {s:y/total for s,y in P.items()}
        if step(P)[1] > x:
            hi = x
        else:
            lo = x
    Q,p,z,mass,T = step(P)
    assert abs(x-p)<D("1e-18") and sum(abs(Q[s]-P[s]) for s in pairs)<D("1e-18")

    def project(v):
        h = [sum(z[j]*v[key(i,j)] for j in I) for i in I]
        bar = sum(z[i]*h[i] for i in I)
        m = [2*y-bar for y in h]
        def score(row):
            _,held,loose,dead,a,t = row
            direct = v[held] if held is not None else sum((m[i] for i in loose),D(0))/2
            return direct+dead*(p*m[0]+(1-p)*m[3])+d*(m[0]-m[3])*(a-p*t)/T
        u = {s:sum(r[0]*score(r) for r in rows[s]) for s in pairs}
        return u,m,score

    v = {(i,j):D((i<3)+(j<3))/2 for i,j in pairs}
    for _ in range(60):
        u,_,_ = project(v)
        lam = u[0,0]-u[3,3]
        v = {s:(u[s]-u[3,3])/lam for s in pairs}
    u,m,score = project(v)
    assert lam > 1 and max(abs(u[s]-u[3,3]-lam*v[s]) for s in pairs)<D("1e-18")
    noise = [2*sum(P[s]*sum(r[0]*(score(r)-u[s])**2 for r in rows[s]) for s in pairs),
             d*p*(1-p)*(m[0]-m[3])**2,
             2*mass*sum(z[i]*z[j]*(v[key(i,j)]-(m[i]+m[j])/2)**2 for i in I for j in I)]
    # Differentiate the full normalised update independently along every basis contrast.
    eps = D("1e-7")
    for s in pairs:
        def shifted(e):
            R = dict(P)
            R[s] += e
            R[3,3] -= e
            return step(R)[0]
        plus,minus = shifted(eps),shifted(-eps)
        fd = sum(v[t]*(plus[t]-minus[t]) for t in pairs)/(2*eps)
        assert abs(fd-lam*v[s]) < D("1e-14")
    kick = sum(v[key(i+3,j+3)]*n for (i,j),n in swap.items())/2
    assert abs(lam*kick-d*p*(m[0]-m[3])*3/(16*T))<D("1e-18")
    scale = kick*((lam-1)*(lam+1)/sum(noise)).sqrt()
    assert min(noise)>0 and kick>0
    print(d,x,lam-1,kick,noise,scale)
    return scale


if __name__ == "__main__":
    for d in (D(".001"),D(".01")):
        with localcontext() as ctx:
            ctx.prec = 26
            low = estimate(d)
            ctx.prec = 45
            high = estimate(d)
            assert abs(low/high-1) < D("1e-10")
            print("75% ratio",NormalDist().inv_cdf(.75)/float(high))
