"""Exact recovery from second moments of the total stress in CLOCK_SQUEEZE.md.

Coordinates are Taylor coefficients, with k! divided out. No time samples,
state fitting or inversion of a floating-point covariance.
"""
from fractions import Fraction as Q


def plus(a, b):
    return [x+y for x,y in zip(a,b)]


def scale(c, a):
    return [c*x for x in a]


def dot(a, b):
    return sum(x*y for x,y in zip(a,b))


def product(A, B):
    return [[dot(row,col) for col in zip(*B)] for row in A]


def gram(A, T):
    return product(product(A, T), list(zip(*A)))


def solve(A):
    n = len(A)
    work = [row[:] + [Q(i==j) for j in range(n)] for i,row in enumerate(A)]
    det = Q(1)
    for i in range(n):
        k = next((j for j in range(i,n) if work[j][i]), None)
        if k is None:
            return 0, None
        if i != k:
            work[i], work[k] = work[k], work[i]
            det *= -1
        det *= work[i][i]
        work[i] = scale(1/work[i][i], work[i])
        for j in range(n):
            if i != j:
                work[j] = plus(work[j], scale(-work[j][i], work[i]))
    return det, [row[n:] for row in work]


def response(m, h0, freeze=False):
    # Start two independent vacua with ħ/V0=κ/6=B0=1. The vacuum is
    # defined at the initial slice. It evolves by the oscillator equations.
    assert sum(m) == h0*h0
    mean = [Q(m[0]),0,0,Q(m[1]),0,0]
    basis = [[Q(i==j) for j in range(6)] for i in range(6)]
    X = [[row] for row in basis]
    B = [Q(1),Q(3*h0)]
    g = []
    rows = []
    for k in range(5):
        P, R = (plus(X[i][k], X[3+i][k]) for i in (0,1))
        if k == 0:
            rows.append(P)
        rows.append(R)
        # g B=B', B''=9(P−R)/2. The frozen control breaks feedback.
        gk = (k+1)*B[k+1] - sum(g[i]*B[k-i] for i in range(k))
        g.append(Q(0) if freeze and k else gk)
        B.append(Q(9,2)*dot(plus(P,scale(-1,R)),mean)/((k+1)*(k+2)))

        def conv(i):
            return [sum(g[j]*X[i][k-j][l] for j in range(k+1)) for l in range(6)]

        for i, mass in ((0,m[0]), (3,m[1])):
            X[i].append(scale(-Q(1,k+1), conv(i+1)))
            X[i+1].append(scale(Q(1,k+1), plus(scale(2*mass, X[i+2][k]),scale(-1,conv(i)))))
            X[i+2].append(scale(-Q(2*mass,k+1), X[i+1][k]))
    return rows, g[1]


def vacuum(m, quantum):
    # Uncentred symmetrized products of (P,r,s) for each mode.
    T = [[Q(0)]*6 for _ in range(6)]
    for i,mass in ((0,m[0]), (3,m[1])):
        T[i][i] = (1 if quantum else 2)*mass**2
        T[i+1][i+1] = T[i+2][i+2] = (2 if quantum else 1)*mass**2
    T[0][3] = T[3][0] = m[0]*m[1]
    return T


def test():
    for h0 in range(2,6):
        for i in range(1,h0*h0//2+1):
            m = (Q(i),Q(h0*h0-i))
            rows, dg = response(m,h0)
            det, inv = solve(rows)
            if m[0] == m[1]:
                assert det == 0
                continue
            assert det != 0 and dg != 0
            assert solve(response(m,h0,True)[0])[0] == 0
            for quantum in (False, True):
                T = vacuum(m, quantum)
                observed = gram(rows, T)
                recovered = gram(inv, observed)
                assert recovered == T
                c = [recovered[j][j]-recovered[j+1][j+1]-recovered[j+2][j+2] for j in (0,3)]
                assert c == [(-3 if quantum else 0)*w**2 for w in m]
                if h0 == 2:
                    print("masses 1,3  det",det,"  g'",dg,"  quantum",quantum,"  residuals",*c)
    print("Exact two-mode response, equal-frequency and constant-g controls passed.")


if __name__ == "__main__":
    test()
