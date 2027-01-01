"""Rational checks of the scalar Hessian and the transverse shift constraint."""
from fractions import Fraction as F
from itertools import product


def principal(lam,h,j,t,r,z,v,c):
    # One rod axis, one real scalar component. Perturb the original
    # first derivatives by multiples of (-lam,h,j), h^2+j^2=1.
    tau, P, b = F(19,20),F(1,9),F(1,7)
    A, gamma, kappa = F(7,8), F(1,4), F(3,2)
    def lag(x):
        def grad(u,p,w):
            return (u-lam*x*w, p+h*x*w, j*x*w)
        def inner(u,w):
            return -u[0]*w[0]+u[1]*w[1]+u[2]*w[2]
        T,R,Q = grad(tau,0,t),grad(0,1,r),grad(b,P,z)
        X = -inner(T,T)
        term = (inner(T,Q)+v*inner(R,Q))**2-c*c*(X*inner(Q,Q)+inner(T,Q)**2)
        return A*X**2+(gamma*inner(T,R)**2-kappa*inner(R,R)+term)/2
    # Exact second derivative for degree <= 4.
    value = (-lag(2)+16*lag(1)-30*lag(0)+16*lag(-1)-lag(-2))/12
    u = t+v*r
    if lam == 0:
        H = -4*A*tau**2*t*t-kappa*r*r+gamma*h*h*t*t
        D = c*c*tau*tau-v*v*h*h
        linear = ((-tau*b+v*(1+h*h)*P)*u+c*c*tau*b*t)
        expected = (H+u*u*h*h*P*P+c*c*t*t*((1-h*h)*P*P-b*b)
                    +2*z*linear-D*z*z)
    else:
        a, U = lam*tau, lam*b+h*P
        y = a*r+h*t
        H = 8*A*a*a*t*t+gamma*y*y
        delta = (a+v*h)**2-c*c*a*a
        center = ((a+v*h)*u+c*c*a*t)*U
        expected = H+((delta*z+center)**2-c*c*U*U*(2*a*t+v*y)**2)/delta
    assert value == expected


def solve(M, rhs):
    a = [list(r)+[b] for r,b in zip(M,rhs)]
    for i in range(len(a)):
        col = a[i][i]
        assert col
        a[i] = [x/col for x in a[i]]
        for j in range(len(a)):
            if j != i:
                a[j] = [x-a[j][i]*y for x,y in zip(a[j],a[i])]
    return [r[-1] for r in a]


def transfer(k, M, u):
    # Direct simultaneous solve in the unreduced vector action, using
    # a=1 and 8 pi G=1, with each independent unit of canonical momentum.
    D = F(k*k,2)
    n = len(u)
    c = [sum(x*y for x,y in zip(row,u)) for row in M]
    system = [list(row)+[-ci] for row,ci in zip(M,c)]
    system.append([-x for x in c]+[D+sum(x*y for x,y in zip(u,c))])
    out = []
    for i in range(n):
        vec = solve(system, [F(j == i) for j in range(n+1)])
        assert vec[-1]*D == u[i]
        out.append(vec[:-1])
    return out


def det(A):
    if not A:
        return F(1)
    return sum((-1)**j*x*det([row[:j]+row[j+1:] for row in A[1:]])
               for j,x in enumerate(A[0]))


def gravity_checks(M,u,k,l,A,B):
    # a=1, 8 pi G=1. Choose H with off-diagonal entries and M-H positive.
    n=len(u)
    ij=list(product(range(n),repeat=2))
    H=[[F(i==j)+F(1,2*n) for j in range(n)] for i in range(n)]
    def contract(X,Y):
        return sum(X[i][j]*Y[j][i] for i,j in ij)
    def wind(X):
        return sum(u[i]*X[i][j]*u[j] for i,j in ij)
    # Trace of the restoring matrix from two direct constrained solves.
    trace_k,trace_l=k*k*contract(A,H), l*l*contract(B,H)
    scale_accel=wind(H)/2
    assert (l*l*trace_k-k*k*trace_l)/(l*l-k*k) == 4*scale_accel
    for w,C in [(k,A),(l,B)]:
        assert det(C)*det(M) == 1 + 2*wind(M)/(w*w)


def vector_checks():
    for n in range(1,6):
        u = [F(i+1) for i in range(n)]
        for coupling in (0,1,3):
            M = [[F((i+2)*(i==j)+coupling*(i+1)*(j+1)) for j in range(n)]
                 for i in range(n)]
            for k,l in [(1,2),(2,5),(3,7)]:
                A,B = transfer(k,M,u),transfer(l,M,u)
                gravity_checks(M,u,k,l,A,B)
                for i,j in product(range(n),repeat=2):
                    assert A[i][j]-B[i][j] == (F(2,k*k)-F(2,l*l))*u[i]*u[j]
    # A spatially dispersive inertia violates the premise and the cancellation.
    M0, M1 = [[F(1),F(0)],[F(0),F(1)]], [[F(2),F(0)],[F(0),F(3)]]
    A,B = transfer(1,M0,[1,1]),transfer(2,M1,[1,1])
    D = [[x-y for x,y in zip(row1,row2)] for row1,row2 in zip(A,B)]
    assert D[0][0]*D[1][1] != D[0][1]*D[1][0]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use ordinary Python with assertions enabled.')
    cases = 0
    for lam, (h,j), t,r,z,v,c in product((-1,0,1), [(1,0),(0,1),(F(-3,5),F(4,5))],
                                         (0,1),(-1,1),(0,2),(F(1,16),F(-1,16)),(F(1,2),F(3,4))):
        principal(lam,h,j,t,r,z,v,c)
        cases += 1
    vector_checks()
    print(cases,'symbol checks and 45 shift and trace comparisons, 90 determinants plus a dispersive control passed.')
