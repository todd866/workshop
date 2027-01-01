"""Exact rational corner coefficients for the two gravitational responses.

No external packages. Ordinary power-series coefficients, without factorials
in the stored arrays. The evolution solver never uses a predicted depth.
"""
from fractions import Fraction as F
from math import comb, factorial


def mul(x, y, i, j):
    return sum((x[a,b]*y[i-a,j-b] for a in range(i+1) for b in range(j+1)
                if x[a,b] and y[i-a,j-b]), F(0))


def multiply(matrix, vector):
    return [sum((v*m for v,m in zip(vector,row)), F(0)) for row in matrix]


def evolve(mat, p, q, sign, I, J, slopes, cosm, kappa):
    """Solve r, log Omega and the components of Phi by their mixed equations."""
    n = len(mat)
    r, inv, ell, omega, w, wo = ({} for _ in range(6))
    phi, mphi = ([{} for _ in mat] for _ in range(2))
    ru, rv, a, b, h, curv = ({} for _ in range(6))
    x, y = ([{} for _ in mat] for _ in range(2))
    r[0,0] = F(2)
    for du,dv,m,k,slope in [(1,0,p,I,slopes[0]),(0,1,q,J,slopes[1])]:
        r[du,dv] = slope
        for z in range(2,k+1):
            back = z-2*m
            r[z*du,z*dv] = (-kappa*m*m*r[back*du,back*dv]/(2*z*(z-1))
                            if back >= 0 else F(0))
        for z in range(k+1):
            ell[du*z,dv*z] = F(0)
            for l in range(n):
                phi[l][du*z,dv*z] = F(0)
    phi[0][p,0] = F(1)
    phi[-1][0,q] = F(sign)
    # A rectangular topological order. All entries in the next row up
    # through column j are available when the (i,j) sources are evaluated.
    for i in range(I+1):
        for j in range(J+1):
            t = (i,j)
            inv[t] = omega[t] = F(0)
            if i+j:
                inv[t] = -mul(r,inv,i,j)/r[0,0]
                omega[t] = sum((2*(s+l)*ell[s,l]*omega[i-s,j-l]
                                for s in range(i+1) for l in range(j+1)),F(0))/(i+j)
            else:
                inv[t], omega[t] = 1/r[t], F(1)
            for l,value in enumerate(multiply(mat,[z[t] for z in phi])):
                mphi[l][t] = value
            w[t] = (cosm if not i+j else F(0)) + kappa*sum(
                mul(phi[l],mphi[l],i,j) for l in range(n))/2
            if i < I:
                ru[t] = (i+1)*r[i+1,j]
                for l in range(n):
                    x[l][t] = (i+1)*phi[l][i+1,j]
            if j < J:
                rv[t] = (j+1)*r[i,j+1]
                for l in range(n):
                    y[l][t] = (j+1)*phi[l][i,j+1]
            if i == I or j == J:
                continue
            wo[t] = mul(omega,w,i,j)
            a[t], b[t] = mul(ru,inv,i,j), mul(rv,inv,i,j)
            h[t] = mul(ru,rv,i,j) + omega[t]/4
            curv[t] = mul(h,inv,i,j)
            dst, den = (i+1,j+1), (i+1)*(j+1)
            r[dst] = (-curv[t]+mul(wo,r,i,j)/4)/den
            ell[dst] = (mul(curv,inv,i,j)-kappa*sum(
                mul(x[l],y[l],i,j) for l in range(n))/2)/den
            for l in range(n):
                phi[l][dst] = -(mul(a,y[l],i,j)+mul(b,x[l],i,j)
                                +mul(omega,mphi[l],i,j)/4)/den
    # Independently require both null constraints at every available order.
    count = 0
    for du,dv,dr,dp in [(1,0,ru,x),(0,1,rv,y)]:
        dl, sq = {}, {}
        for i in range(I+1-2*du):
            for j in range(J+1-2*dv):
                z = i if du else j
                dl[i,j] = (z+1)*ell[i+du,j+dv]
                sq[i,j] = sum(mul(zl,zl,i,j) for zl in dp)
                residual = ((z+2)*(z+1)*r[i+2*du,j+2*dv] -
                            2*mul(dl,dr,i,j) + kappa*mul(r,sq,i,j)/2)
                assert residual == 0, (i,j,du,dv,residual)
                count += 1
    # Reconstruct both curvatures from the metric alone. Solve the
    # identities Omega^2 K = 4 L_uv and Omega^2(r^2 J-1) = 2 (r^2)_uv.
    area = {t: mul(r,r,*t) for t in r}
    prod, angular, gauss = {}, {}, {}
    for i in range(I):
        for j in range(J):
            t, dst = (i,j), (i+1,j+1)
            fac = (i+1)*(j+1)
            gauss[t] = prod[t] = angular[t] = F(0)
            gauss[t] = 4*fac*ell[dst]-mul(omega,gauss,i,j)
            prod[t] = omega[t]+2*fac*area[dst]-mul(omega,prod,i,j)
            angular[t] = (prod[t]-mul(area,angular,i,j))/area[0,0]
            assert angular[t] == w[t]
    return ell, angular, count, gauss


def c(p, j):
    return F(factorial(p),factorial(j)*factorial(p+j))


def coeffs(p, q, d):
    def term(i, j):
        return ((p+i)*(q+j)+i*j)*c(p,i)*c(q,j)
    C = sum(c(p,i)*c(q,d-1-i) for i in range(d))
    B = sum(term(i,d-i) for i in range(d+1))/((p+d)*(q+d))
    assert C == F(comb(p+q+2*d-2,d-1)*factorial(p)*factorial(q),
                  factorial(p+d-1)*factorial(q+d-1))
    s = p+q
    assert B/C == F(2*d*(s+d-1)+s*(s-1),d*(s+d)*(p+d)*(q+d))
    return C,B


def path(n):
    return [[3 if i == j else int(abs(i-j) == 1)
             for j in range(n)] for i in range(n)]


def run(name, mat, p, q, depth, slopes, cosm, kappa):
    n = len(mat)
    v = [F(int(i==n-1)) for i in range(n)]
    moments = []
    for _ in range(n):
        moments.append(v[0])
        v = multiply(mat,v)
    assert next((i for i,z in enumerate(moments) if z), None) == depth
    pad = depth if depth else n
    I,J = p+pad+1,q+pad+1
    plus = evolve(mat,p,q,1,I,J,slopes,cosm,kappa)
    minus = evolve(mat,p,q,-1,I,J,slopes,cosm,kappa)
    contrast = [{ij: scale*(a[ij]-b[ij]) for ij in a}
                for a,b,scale in zip(plus[:2],minus[:2],(2,1))]
    gauss = {ij: value-minus[3][ij] for ij,value in plus[3].items()}
    if depth is None:
        assert not any(any(z.values()) for z in (*contrast,gauss))
        print(name, "all tested coefficients vanish", I,J)
    else:
        C,B = coeffs(p,q,depth)
        lead = 2*kappa*moments[depth]*F(-1,4)**(depth-1)
        for series, d, prediction in zip(contrast,(depth,depth-1),(lead*B/4,lead*C)):
            assert series[p+d,q+d] == prediction != 0
            assert all(not value for (i,j),value in series.items() if i<p+d or j<q+d)
        corner = gauss[p+depth-1,q+depth-1]
        assert all(not z for (i,j),z in gauss.items() if i<p+depth-1 or j<q+depth-1)
        loop = contrast[0][p+depth,q+depth]
        mean = 2*loop/corner  # radial area has leading factor 1/2
        assert mean == F(1,(p+depth)*(q+depth))
        assert 4*loop/contrast[1][p+depth-1,q+depth-1] == B/C
        print(name, "p,q",p,q,"order",depth,"moment",moments[depth],
              "boost",loop,"angular",lead*C,"ratios",mean,B/C)
    return plus[2]+minus[2]


def main():
    for p in range(1,9):
        for q in range(1,9):
            last = None
            for d in range(1,17):
                C,B = coeffs(p,q,d)
                assert C > 0 and B > 0 and (last is None or B/C < last)
                last = B/C
    print("1024 rational convolution, ratio and ordering controls")
    base = ((F(-1,2),F(1,2)),F(0),F(1))
    other = ((F(1,5),F(2,5)),F(1,7),F(2,3))
    total = sum(run("path",path(d+1),2,3,d,*base) for d in range(1,7))
    # A diamond with walk weights +1 and -1. Equal central diagonal
    # entries cancel for every power. Unequal entries expose the next order.
    diamond = [[4,1,1,0],[1,4,0,1],[1,0,4,-1],[0,1,-1,4]]
    total += run("dark",diamond,2,3,None,*base)
    diamond[1][1] = 5
    total += run("delayed",diamond,2,3,3,*base)
    total += run("changed corner",diamond,1,2,3,*other)
    total += run("changed shape",path(5),3,1,4,*other)
    print(total, "null constraint coefficients vanish exactly")
    # Selected Gaussian modes, with and without the private Q covariance.
    for i in range(241):
        z = F(-i,400)
        for qc in (F(3,5),F(0)):
            assert min((1+qc)*(1+z),(1-qc)*(1-z)) >= F(1,4)
            entangled = min((1+qc)*(1-z),(1-qc)*(1+z)) < F(1,4)
            assert entangled == (qc != 0 and z < F(-3,8))
    print("482 two-mode physicality and partial-transpose controls")


if __name__ == "__main__":
    main()
