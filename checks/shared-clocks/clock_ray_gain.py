"""Local numerical checks of CLOCK_RAY_GAIN.md, Python 3.10+, assertions on."""
from fractions import Fraction as Q
from math import cos, sin, pi, sqrt, fsum, gamma, factorial, log1p, expm1

W = 21/1210
OM = sqrt(551/110)
A = 9/5
K = W*4/(3*sqrt(A)*OM)


def moments(a, n=9):
    # Powers of the half-chain stiffness at the endpoint.
    row = [1.]+[0.]*n
    out = []
    for _ in range(n):
        out.append(row[0])
        row = [(3+a)*row[0]-row[1]] + [
            3*row[j]-row[j-1]-row[j+1] for j in range(1,n)] + [0.]
    return out


L = moments(.6)
U = moments(1.1)
P = [(-1)**j*m/factorial(2*j) for j,m in enumerate(L)]
G = [(-1)**j*(.9*x+.1*y)/factorial(2*j+1) for j,(x,y) in enumerate(zip(L,U))]
assert abs(P[1]+A) < 1e-14 and abs(G[1]+3.65/6) < 1e-14


def poly(coef,x):
    y = 0.
    for c in reversed(coef):
        y = y*x+c
    return y


def impulse(b, theta, ys, us, n):
    # Numerical retarded integral on scaled time [-2,2], not the cap formula.
    # Tables cover the compact example offsets only.
    z = sqrt(b)
    h = 4/n
    kernel = [h*b*j*h*poly(G,b*(j*h)**2) for j in range(n+1)]
    ts = [i*h-2 for i in range(n+1)]
    f = []
    for i,t in enumerate(ts):
        free = cos(theta+OM*z*t)
        for y,u in zip(ys,us):
            d = (t-y)**2
            free += ((1-b*u)*d*poly(P[1:], b*d)-u)/4
        back = sum(kernel[i-j]*q for j,q in enumerate(f))
        f.append(max(0.,free-back))
    assert max(f[:2]+f[-2:]) == 0.
    c = h*fsum(q*cos(OM*z*t) for q,t in zip(f,ts))
    s = h*fsum(q*sin(OM*z*t) for q,t in zip(f,ts))
    # Relative change of squared endpoint amplitude.
    k = z*W/OM
    return 2*k*(cos(theta)*s+sin(theta)*c)+k*k*(s*s+c*c)


def pairs():
    # Opposite phases and time-reflected input, preserving the incident law.
    # A single sign and its reverse can give opposite work.
    runs = 0
    for r in (2.5,6.5):
        ys = [-.35,-.1,.2,.25]
        us = [0.]*4 if r == 2.5 else [.09,.05,.13,.17]
        for theta in (.22,.85):
            H = cos(theta)-(sum(us)+A*sum(y*y for y in ys))/4
            assert H > 0
            limit = K*K*H**3*r/2*((r+2)*sin(theta)**2-1)
            errors = []
            for b,n in ((1e-5,400),(1e-7,800),(1e-9,1200),(1e-9,1800)):
                x = impulse(b,theta,ys,us,n)
                y = impulse(b,-theta,[-d for d in ys],us,n)
                runs += 2
                assert x > 0 > y
                drift = (expm1(-r/2*log1p(x))+expm1(-r/2*log1p(y)))/(2*b)
                errors.append(abs(drift/limit-1))
            print(f"r={r} phase={theta}, predicted={limit:.9g} measured={drift:.9g}")
            assert max(errors[-2:]) < .002
        # At the lower boundary of the stopped interval, the gap can be b/2.
        for x in (.25,.5):
            b = 1e-9
            theta = .32
            H = cos(theta)-x-(sum(us)+A*sum(y*y for y in ys))/4
            loss = [x+u-b*x*u for u in us]
            up = impulse(b,theta,ys,loss,1400)
            dn = impulse(b,-theta,[-d for d in ys],loss,1400)
            assert up > 0 > dn
            drift = (expm1(-r/2*log1p(up))+expm1(-r/2*log1p(dn)))/(2*b)
            limit = K*K*H**3*r/2*((r+2)*sin(theta)**2-1)
            assert abs(drift/limit-1) < .002
            runs += 2
        assert impulse(.00001,2.4,ys,us,400) == 0
        runs += 1
    return runs


def averages():
    for random_amplitudes in (False,True):
        j = 4 if random_amplitudes else 0
        m = 1.5+j
        r = m+1
        p = m+3
        n = 8192
        values = [pi*(i+.5)/n-pi/2 for i in range(n)]
        I = fsum(cos(t)**p for t in values)/(2*n)
        J = fsum(cos(t)**p*sin(t)**2 for t in values)/(2*n)
        assert abs(I-gamma((p+1)/2)/(2*sqrt(pi)*gamma((p+2)/2))) < 1e-12
        assert abs(J/I-1/(r+4)) < 1e-12
        for jx in range(51):
            x = jx/100
            vals = [(cos(t),max(0.,cos(t)-x)**p) for t in values]
            s = fsum(h for c,h in vals)
            jx2 = fsum((1-c*c)*h for c,h in vals)
            loss = x*fsum(c*h for c,h in vals)
            assert abs(s-loss-(r+4)*jx2) < 1e-10*s
            assert 0 < jx2 <= s/(r+4)+1e-10*s
            for q in (r,r+1):
                assert -q*s/2+q*(q+2)*jx2/2 < 0
        C = 2/16*4**j*(4*pi/A)**1.5*gamma(4)/gamma(4+m)*I
        D = K*K*C*r/(r+4)
        print(f"r={r}  I={I:.10g}  angular ratio={J/I:.10g}  D={D:.10g}")
        assert D > 0
        for i in range(1,1001):
            q = Q(i,1001)*(Q(r)+2)
            assert -q/2 + q*(q+2)/(2*(Q(r)+4)) == q*(q-Q(r)-2)/(2*(Q(r)+4)) < 0


if __name__ == "__main__":
    averages()
    print("Retarded solves:",pairs())
