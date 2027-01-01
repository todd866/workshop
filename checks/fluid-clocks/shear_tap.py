"""ShearTap controls. Python 3.11+, standard library only."""
from fractions import Fraction as F
from itertools import product
from math import comb, cos, pi, sin, sqrt
from random import Random


def phase_check():
    # Directly average three partially overlapping packets. The integer
    # amplitudes below omit a common divisor of five. Four Gaussian units
    # integrate the required complex phase moments exactly.
    a, b = [4, 3, 5], [3, 4, 0]
    events = range(3)
    D = 2
    tested = 0
    for t in product(range(3), repeat=3):
        overlaps = [[max(0, 2-abs(i-j)) for j in t] for i in t]
        for rows in product((1, -1), repeat=3):
            u = [(1, r) for r in rows]
            matrices = []
            for phases in product((1, -1, 1j, -1j), repeat=3):
                # Construct the fields and integrate their outer product.
                mat = [[0j, 0j], [0j, 0j]]
                for tick in range(4):
                    live = [i for i in events if t[i] <= tick < t[i]+2]
                    def field(v, j):
                        return sum(v[i]*phases[i]*u[i][j] for i in live)
                    for j, k in product(range(D), repeat=2):
                        mat[j][k] += field(a,j).conjugate()*field(b,k)
                matrices.append(mat)
                tested += 1
            observed = sum(int(z.real*z.real + z.imag*z.imag)
                           for mat in matrices for row in mat for z in row)
            predicted = 0
            for i,j in product(events,repeat=2):
                predicted += 4*a[i]*b[i]*a[j]*b[j]*(1+rows[i]*rows[j])**2
                if i != j:
                    predicted += D**2 * (a[i]*b[j]*overlaps[i][j])**2
            assert observed == len(matrices)*predicted
            assert sum(mat[0][0]+mat[1][1] for mat in matrices) == (
                len(matrices)*2*D*sum(a[i]*b[i] for i in events))
    print(tested, "exact finite fields, including collisions")


def constants(D):
    beta = F(2,3)-F(1,6*D)
    return (D-F(9,16)*(1+beta))/(3*D), beta


def quality(D, fraction):
    # r=1/5 and hence h=4/5 for a contributing founder.
    A, beta = constants(D)
    z, u = fraction*F(4,5), fraction*F(16,25)
    return z*z/(z*z+A*u+beta)


def differences(D, f):
    return [quality(D,F(j+1,f))-quality(D,F(j,f))-F(1,10) for j in range(f)]


def gradient(delta, p):
    n = len(delta)-1
    return sum(x*comb(n,j)*p**j*(1-p)**(n-j) for j,x in enumerate(delta))


def founders():
    assert constants(8) == (F(1811,6144), F(31,48))
    for f in (2,4,8):
        delta = differences(8,f)
        print("founders", f, "conditional differences", *(round(float(x),7) for x in delta))
        if f == 2:
            assert min(delta)>0
        if f == 4:
            assert delta[0]<0<min(delta[1:])
            # In odds p/(1-p) the numerator has one sign change.
            lo, hi = F(0), F(1)
            for _ in range(40):
                mid = (lo+hi)/2
                if gradient(delta,mid)<0:
                    lo = mid
                else:
                    hi = mid
            print("frequency threshold between", float(lo), float(hi))
        if f == 8:
            assert max(delta)<0
    for D in (8,64,216,512,1000,4096):
        # A rational parametrisation of the lossless splitter.
        taps = []
        for j in range(1,1000):
            t = F(j,1000)
            a, b = (1-t*t)/(1+t*t), 2*t/(1+t*t)
            assert a*a+b*b == 1
            if F(1,6) <= b*b <= F(1,4):
                taps.append((b*b,2*a*b))
        A, beta = constants(D)
        m = 1
        for r,h in taps:
            for _,k in [(0,0)]+taps:
                z, u = (h+k)/2, (h*h+k*k)/2
                gain = z-(z*z+A*u+beta)/4
                rival = (k*k/4)/(k*k/4+A*k*k/2+beta)
                m = min(m,gain-rival-r/2)
        assert m > F(1,100)
        print("D",D,"pair tests",len(taps)*(len(taps)+1),"min margin",float(m))


def moving_fields(trials=2400):
    # Actual continuous onset times, private phase marks, distinct rates.
    # Integrate each piecewise constant field between successive edges.
    rng = Random(5937)
    D, w = 8, 1/8
    A, beta = constants(D)
    for contributors in (0,4,8):
        data = []
        for actor, side in product(range(D),range(2)):
            phi = rng.random()*2*pi
            r = .2 if actor<contributors else 0
            a,b = sqrt(1-r),sqrt(r)
            if side:
                a,b = b,a
            for j in range(3):
                rate = .5+.25*cos(phi+2*pi*j/3)
                data.append((rate,a,b))
        M = sum(p for p,_,_ in data)
        assert abs(M-24)<1e-10
        tr, power = 0., 0.
        for _ in range(trials):
            edges = []
            for p,a,b in data:
                t = rng.random()/p
                if t>=1:
                    continue
                phi,theta = rng.random()*2*pi,rng.random()*2*pi
                row = [complex(cos(phi+j*theta),sin(phi+j*theta)) for j in range(D)]
                edges.extend([(t,a,b,row),(t+w,-a,-b,row)])
            X,Y = [0j]*D,[0j]*D
            C = [[0j]*D for _ in range(D)]
            last = 0.
            for t,a,b,u in sorted(edges):
                dt = (t-last)*2/(M*w)
                for j in range(D):
                    val = X[j].conjugate()*dt
                    for k in range(D):
                        C[j][k] += val*Y[k]
                for j in range(D):
                    X[j] += a*u[j]
                    Y[j] += b*u[j]
                last=t
            tr += sum(C[j][j].real for j in range(D))/D
            power += sum(abs(z)**2 for row in C for z in row)/D
        z,u = .8*contributors/D,.64*contributors/D
        pred = float(z*z+A*u+beta)
        print("contributors",contributors,"trace",round(tr/trials,5),z,
              "power",round(power/trials,5),round(pred,5))
        assert abs(tr/trials-z)<.04 and abs(power/trials-pred)<.10


def delayed_overlap(w, shift):
    # Integrate triangular onset density times squared packet overlap
    # piecewise by Simpson's rule, exact on each cubic.
    def integrand(t):
        return max(0,1-abs(t))*max(0,1-abs(t+shift)/w)**2
    cuts = sorted({F(-1),F(0),F(1),-shift-w,-shift,-shift+w})
    return sum((b-a)*(integrand(a)+4*integrand((a+b)/2)+integrand(b))/6
               for a,b in zip(cuts,cuts[1:]))


def delay_checks():
    eps = F(1,1000)
    count = 0
    for D in (8,27,64,125,512,4096):
        w = F(1,D)
        eta = 2*w/3-w*w/6
        assert delayed_overlap(w,0) == eta
        for step in range(-50,51):
            shift = eps*w*step/50
            val = delayed_overlap(w,shift)
            assert abs(val-eta) <= 2*w*w/3000
            assert (1-eps)**2*eta <= val <= (1+eps)*eta
            count += 1
    print(count, "rational delay integrals pass")


if __name__ == "__main__":
    phase_check()
    delay_checks()
    founders()
    moving_fields()
