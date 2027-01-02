"""Construct one fixed orthogonal map per finite horizon. Python standard library."""
from fractions import Fraction as F
from math import sqrt, fsum


def dot(x, y):
    return fsum(a*b for a, b in zip(x, y))


def reflect(x, w):
    t = 2*dot(x, w)
    return [a-t*b for a, b in zip(x, w)]


def orbit(H, d):
    n = H+1
    # Cholesky rows with the required signed correlations.
    v = []
    for i in range(n):
        row = []
        for j in range(i):
            row.append((1/sqrt(1+d*(i-j))-dot(row, v[j]))/v[j][j])
        row.append(sqrt(1-dot(row, row)))
        v.append(row+[0.0]*(H-i))

    # Compose reflections that send each v[i] to v[i+1].
    mirrors = []

    def step(x):
        for w in mirrors:
            x = reflect(x, w)
        return x

    for i in range(H):
        b = [a-y for a, y in zip(step(v[i]), v[i+1])]
        norm = sqrt(dot(b, b))
        mirrors.append([a/norm for a in b])

    x = v[0]
    err = 0
    for k in range(n):
        err = max(err, abs(x[0]**2-1/(1+d*k)), abs(dot(x, x)-1),
                  max(abs(a-b) for a, b in zip(x, v[k])))
        x = step(x)
    assert err < 1e-10
    return err


if __name__ == "__main__":
    errors = [orbit(h, d) for h in (2, 4, 8, 16, 32, 64)
              for d in (.01, .1, 1., 10.)]
    print(len(errors), "orbits, max error", max(errors))
    for i in range(1, 101):
        r = F(i, 101)
        for n in range(1, 33):
            slow = r**(-n)-1
            fast = r**(-2*n)-1
            assert fast-2*slow == slow**2
            assert 3*fast/2-(slow+fast) == slow**2/2
            assert (1/(1+n*r))**(-1)-1 == n*r
    print("3200 exact comparisons")
