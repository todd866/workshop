"""No external packages. Complex overlaps checked to 1e-10."""
from cmath import exp, pi
from fractions import Fraction as Q


def check(m, coupled):
    root = exp(2j*pi/m)
    def amp(a,b,t):
        return root**(coupled*a*b + t*(a+b))/m
    for j in range(m):
        global_overlap = sum(amp(a,b,j)*amp(a,b,0).conjugate()
                             for a in range(m) for b in range(m))
        assert abs(global_overlap-int(j == 0)) < 1e-10
        for a in range(m):
            for b in range(m):
                rho = sum(amp(a,c,j)*amp(b,c,j).conjugate() for c in range(m))
                expected = (int(a == b) if coupled else root**(j*(a-b)))/m
                assert abs(rho-expected) < 1e-10
    return Q(2*sum(a+b for a in range(m) for b in range(m)), m*m)


if __name__ == "__main__":
    for m in range(2,18):
        assert check(m,True) == check(m,False) == 2*(m-1)
        for g in range(1,24):
            for d in range(1,g+1):
                devices = (g+d-1)//d
                cost = devices*(m-1)
                assert g*(m-1) <= d*cost
                assert (g*(m-1) == d*cost) == (g % d == 0)
    print("32 clock states, 4416 grouped access cases passed")
