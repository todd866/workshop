"""Finite angular enumeration and spectral checks for CLOCK_PLATEAU.md.
Only the standard library is needed. All quantum checks below take omega=1.
"""
from cmath import exp as phase
from fractions import Fraction as F
from itertools import product
from math import comb, cos, exp, fsum, lgamma, pi, sin, sqrt

def words():
    cases = 0
    for k in range(2,11):
        D = 2**k
        labels = sorted(sum(n*F(1,2**i) for i,n in enumerate(ns,1))
                        for ns in product((-1,1),repeat=k))
        assert labels == [F(2*j+1,D)-1 for j in range(D)]
        assert sum(q*q for q in labels)/D == (1-F(1,4**k))/3
        for R in (1,2,5):
            N = R*k
            B = sqrt((N+1)**2/4+1.5*N)
            for r in (1-R, (1-R)*.37, 0, (R-1)*.83, R-1):
                vs = [sqrt(B*B+2*(r+u)) for u in labels]
                for x in (1, 2, pi, .17*D, .55*D, 3*pi*D/8):
                    amp = abs(sum(phase(1j*B*x*(v-B)) for v in vs))/D
                    assert amp <= 1/D+5/(4*x)+1e-11
                    cases += 1
    print("Dyadic labels through k=10. Phase inequalities:",cases)

def prepare(B, v, cutoff):
    a = exp(lgamma(1+(B+v)/2) - (lgamma(1+B)+lgamma(1+v))/2)
    c = [a]
    for j in range(cutoff-1):
        c.append(c[-1]*(j+(v-B)/2)/sqrt((j+1)*(j+v+1)))
    return c

def moments(B, v, y, cutoff):
    # Applying K and D to a state of finite support requires one extra row.
    c = prepare(B,v,cutoff)
    z = [a*phase(-1j*y*(2*j+v-B)) for j,a in enumerate(c)]
    K, D = [0j]*(cutoff+1), [0j]*(cutoff+1)
    for j,a in enumerate(z):
        f = sqrt((j+1)*(j+1+v))
        K[j+1] += f*a
        D[j+1] -= 1j*f*a
        if j:
            h = sqrt(j*(j+v))
            K[j-1] += h*a
            D[j-1] += 1j*h*a
    z.append(0j)
    def ip(a,b):
        return fsum((u.conjugate()*w).real for u,w in zip(a,b))
    b = 12*(1+9/4)/12-1.5
    xi = (1+9/4)/12
    E = [a+b*d for a,d in zip(K,D)]
    P = [e-4*xi*(a+d/2) for e,a,d in zip(E,K,D)]
    return (ip(z,z), ip(z,E), ip(z,P), ip(E,E), ip(P,P), ip(E,P),
            fsum(((2*j+v-B)*a)**2 for j,a in enumerate(c)))

def noise_test():
    for k in (4,6):
        N=k
        B=sqrt((N+1)**2/4+1.5*N)
        D=2**k
        expected=(1-4**(-k))/(3*B*(B**2-1))
        def det(row):
            mass,u,v,uu,vv,uv,_=row
            return ((uu-u*u/mass)*(vv-v*v/mass)-(uv-u*v/mass)**2)/mass**2
        for cutoff in (24,128,512):
            worst=0
            for y in (0,.27,.87,1.5,4.8):
                ref=det(moments(B,B,y,cutoff))
                rows=[moments(B,sqrt(B*B+2*((2*j+1)/D-1)),y,cutoff) for j in range(D)]
                av=[fsum(s)/D for s in zip(*rows)]
                worst=max(worst,abs(det(av)/ref-1-expected),abs(av[6]/(B+1)-expected),
                          abs(av[1]),abs(av[2]))
            if cutoff==512:
                assert worst < 2e-7
            print(f"k={k} modes={cutoff:3d} noise ratio excess {expected:.8f} max residual {worst:.2e}")

def coeffs(v,mu,L):
    # Change Laguerre parameter from v to mu for a pairwise radial overlap.
    a=[1.]
    for j in range(1,L):
        a.append(a[-1]*(v-mu+j-1)/j)
    return a

def overlap_matrix(v,w,L):
    mu=(v+w)/2
    a,b=coeffs(v,mu,L),coeffs(w,mu,L)
    def norms(x):
        return [exp(lgamma(j+x+1)-lgamma(j+1)) for j in range(L)]
    u,f,g=map(norms,(mu,v,w))
    return [[fsum(a[i-j]*b[h-j]*u[j] for j in range(min(i,h)+1))/sqrt(f[i]*g[h])
             for h in range(L)] for i in range(L)]

def full_read():
    # Compute the norm of the actual all-X+ component, using distinct
    # radial functions in each sector. No common-basis assumption.
    k=4
    D=2**k
    B=sqrt((k+1)**2/4+1.5*k)
    vs=[sqrt(B*B+2*((2*i+1)/D-1)) for i in range(D)]
    xs=(0.,.01,.5,2.,4.,8.,16.,3*pi*D/8)
    previous=None
    for L in (12,32):
        cc=[prepare(B,v,L) for v in vs]
        tail=sqrt(max(abs(1-fsum(a*a for a in c)) for c in cc))
        probs=[0.]*len(xs)
        for i,v in enumerate(vs):
            for h,w in enumerate(vs[:i+1]):
                gram=overlap_matrix(v,w,L)
                terms=[(cc[i][r]*cc[h][s]*gram[r][s], B*(2*(r-s)+v-w))
                       for r in range(L) for s in range(L)]
                for j,x in enumerate(xs):
                    probs[j]+=(1 if i==h else 2)*fsum(a*cos(x*t) for a,t in terms)/D**2
        assert abs(probs[0]-1)<2*tail+1e-12
        V=(1-4**(-k))/(3*B*(B-1))
        for x,p in zip(xs[1:],probs[1:]):
            err=sqrt(8/(3*k**3))
            assert p<=(1/D+5/(4*x)+err+tail)**2+1e-12
            assert 1-p<=(B*x)**2*V+2*tail+tail**2+1e-12
        print(f"Full read L={L} max discarded norm {tail:.2e}")
        if previous:
            print("Max change on refinement %.2e" % max(abs(a-b) for a,b in zip(probs,previous)))
        previous=probs
    for x,p in zip(xs,probs):
        print(f"x={x:9.5f} opposing branch all-plus probability {p:.8f}")
    assert abs((1-probs[1])/(B*xs[1])**2/V-1)<.01

def examples():
    for R,k in ((4,12),(4,16),(4,20),(16,16)):
        N=R*k
        B=sqrt((N+1)**2/4+1.5*N)
        D=2**k
        floor=sqrt(8*R/(3*N**3))
        bound=(sqrt(R)*(1/D+5/256)+floor)**2
        end=3*pi*D/8
        print(f"R={R} k={k} B={B:.6f} 64<=x<={end:.3f} failure <= {bound:.8f} (rounded)")
        if (R,k)==(4,16):
            delta=1e-5
            loss=(sqrt(R)*(1/D+5/256)+sqrt(8/N**3)*(sqrt(R/3)+delta)+4*1024*delta/3)**2
            print(f"With L2 mismatch {delta} through x=1024, failure <= {loss:.8f} (rounded)")
            print(f"At x=64, L=1 requires M^2 H V > {(B+1)*(32*B+1/(512*B)):.5f} (rounded)")
            print(f"At omega=1.5, x=64 corresponds to log cosmic age ratio {128*B:.5f}")

if __name__=="__main__":
    words()
    noise_test()
    full_read()
    examples()
