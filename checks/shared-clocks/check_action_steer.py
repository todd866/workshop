"""Direct real matrix simulation in the plus/minus basis."""
from math import pi, sin, cos, isclose


def check(m, j):
    x, y = (1., 0.) if j == 0 else (0., 1.)
    charge = 0.
    for i in range(m):
        a = (i+.5)*pi/(2*m)
        u, v = -sin(a), cos(a)
        projection = u*x + v*y
        charge += projection**2
        x, y = x-2*projection*u, y-2*projection*v
        assert abs(x*x+y*y-1) < 1e-10
    assert abs(x-(j if m%2 else -j)) < 1e-10 and abs(y-(1-j)) < 1e-10
    return charge


if __name__ == "__main__":
    for m in range(1,202,2):
        w = check(m,0)
        assert isclose(w, m*sin(pi/(4*m))**2)
        assert isclose(w+check(m,1), m)
        assert .5-1e-10 <= m*w <= pi**2/16+1e-10
        n = m*m
        pooled = n*w + m-1
        separate = n*(w + m-1)
        assert 2*n <= (pooled+1)**2+1e-8
        assert n <= 2*separate+1e-8
        if m in (1,3,9,101):
            print(m, n, round(pooled,4), round(separate,4))
    # Even counts implement a different gate on the second column.
    check(2,1)
