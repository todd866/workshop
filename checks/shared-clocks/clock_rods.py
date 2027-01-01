"""Independent checks of CLOCK_RODS.md. Only the Python standard library.
Use 8 pi G = 1, two probe doublets per copy and a unit-winding rod triad.
"""
from math import cosh, sinh, sqrt
from cmath import exp

alpha, kappa, m, k, amp = 1., 1., 6, 1, 1/8
c = (.5, .75)
K = tuple(k*k*x*x for x in c)
Bdiag = (2., 2.)
g0, d0 = -1., (.125, -.125)
U0 = amp**2*sum(K)
V0 = amp**2*sum(Bdiag)
D0 = 12*alpha-m*(U0+6*V0)
C0 = 3*alpha-m*(U0+3*V0)/2
assert D0 > 0 and C0 > 0


def dot(x, y):
    return (x.conjugate()*y).real


def rhs(state, g, d):
    # Solve the coupled velocity Hessian in the reduced Lagrangian,
    # eliminating the two acceleration vectors before solving for T''.
    T, tau, x, y, bx, by = state
    q, b = (x, y), (bx, by)
    L, D, R = [], 12*alpha*tau**2, 0.
    for i in range(2):
        v = d[i]*T
        assert tau > 0 and abs(v)/tau < min(c[i], 1-c[i])
        e = tau*b[i] - v*k*1j*q[i]
        F = K[i]*q[i]
        G = Bdiag[i]*q[i]+g*q[1-i]
        h = 2*tau*b[i]-v*k*1j*q[i]
        r = (v*k*1j*e - tau**2*F - tau**4*G
             + tau**2*d[i]*k*1j*q[i] + tau*v*k*1j*b[i])
        D += m*(abs(b[i])**2-dot(q[i], F+6*tau**2*G)-abs(h/tau)**2)
        R += m*(v*d[i]*k**2*abs(q[i])**2+dot(2*tau*F+4*tau**3*G, b[i])
                -dot(h,r)/tau**2)
        L.append((h,r))
    assert D > 0
    dtau = R/D
    return (tau, dtau, bx, by, *((r-h*dtau)/tau**2 for h,r in L))


def evolve(sig, t, steps, g=g0, d=d0):
    def advance(u, w, scale):
        return tuple(a+scale*b for a,b in zip(u,w))
    h = t/steps
    s = (0., 1., amp+0j, sig*1j*amp, 0j, 0j)
    for _ in range(steps):
        a = rhs(s,g,d)
        b = rhs(advance(s,a,h/2),g,d)
        f = rhs(advance(s,b,h/2),g,d)
        j = rhs(advance(s,f,h),g,d)
        s = tuple(z+h*(v+2*w+2*x+y)/6 for z,v,w,x,y in zip(s,a,b,f,j))
    return s


def geometry(t):
    # Exact expanding solution with a(0)=1, a''=kappa*a/2.
    h = sqrt(kappa/2)
    initial_rate = sqrt(C0/3+h**2)
    a = cosh(h*t)+initial_rate*sinh(h*t)/h
    da = h*sinh(h*t)+initial_rate*cosh(h*t)
    assert abs(3*da**2-C0-1.5*kappa*a*a) < 1e-12
    return a


def full_lagrangian(state, a, metric, R, pos):
    # a^4 L, keeping the inverse conformal metric and rod derivatives
    # variable. Real field components keep complex-step perturbations separate.
    time,tau,x,y,dx,dy = state
    def gram(v,w):
        return sum(v[i]*metric[i][j]*w[j] for i in range(4) for j in range(4))
    timegrad = [tau,0.,0.,0.]
    X = -gram(timegrad,timegrad)
    val = alpha*X**2-kappa*a*a*sum(gram(r,r) for r in R)/2
    for axis,r in enumerate(R):
        rot = exp(1j*k*pos[axis])
        for sign in (1,-1):
            fields, grads = [], []
            for z,w in ((x,dx),(y,dy)):
                u = rot*(z if sign == 1 else z.conjugate())
                grad = [rot*(w if sign == 1 else w.conjugate()),0j,0j,0j]
                grad[axis+1] = 1j*k*u
                fields.append([u.real,u.imag])
                grads.append([[l.real for l in grad],[l.imag for l in grad]])
            for j in range(2):
                for f in range(2):
                    p = grads[j][f]
                    tp = gram(timegrad,p)
                    D = tp+sign*d0[j]*time*gram(r,p)
                    val += (D**2-c[j]**2*(X*gram(p,p)+tp**2))/2
                    val -= X**2*fields[j][f]*(Bdiag[j]*fields[j][f]+g0*fields[1-j][f])/2
    return val

def check_tensor(s,t,pos):
    a = geometry(t)
    met = [[float(i==j)*(-1 if i==0 else 1) for j in range(4)] for i in range(4)]
    R = [l.copy() for l in met[1:]]
    base = full_lagrangian(s,a,met,R,pos)
    eps = 1e-24
    error = 0.
    for i in range(4):
        for j in range(i,4):
            mod = [l.copy() for l in met]
            mod[i][j] = mod[j][i] = met[i][j]+eps*1j
            slope = full_lagrangian(s,a,mod,R,pos).imag/eps
            stress = met[i][j]*base - (2 if i==j else 1)*slope
            expect = 0.
            if i==j:
                expect = C0+1.5*kappa*a*a if i==0 else C0/3-.5*kappa*a*a
            error = max(error, abs(stress-expect))
    for i in range(3):
        mod = [l.copy() for l in R]
        mod[i][0] += eps*1j
        error = max(error, abs(full_lagrangian(s,a,met,mod,pos).imag/eps))
    return error


def contrast(t,steps,g=g0,d=d0):
    return evolve(1,t,steps,g,d)[0]-evolve(-1,t,steps,g,d)[0]


if __name__ == '__main__':
    pred = 14*m*k*g0*amp**2*(d0[0]-d0[1])/D0
    print('D',D0,'C',C0,'predicted clock derivative difference',pred)
    for t in [.1,.05,.025,.0125]:
        z = 6*contrast(t,80)/t**3
        print('t',t,'measured cubic coefficient x 6',z)
    assert abs(z/pred-1) < .0005
    assert abs(contrast(.3,128,g=0.)) < 1e-13
    assert abs(contrast(.3,128,d=(.125,.125))) < 1e-13
    assert abs(contrast(.3,128,g=-g0)+contrast(.3,128)) < 1e-13
    err = 0.
    for sig in (1,-1):
        for t in (0.,.1,.3,.5):
            s = evolve(sig,t,256)
            coarse = evolve(sig,t,128)
            assert max(abs(x-y) for x,y in zip(s,coarse)) < 1e-8
            for pos in [(0.,0.,0.),(.42,.78,1.65)]:
                err = max(err, check_tensor(s,t,pos))
        print('orientation',sig,'clock at t=.5',s[0],'scale factor',geometry(.5))
    print('max stress or temporal rod current error',err)
    assert err < 2e-9
