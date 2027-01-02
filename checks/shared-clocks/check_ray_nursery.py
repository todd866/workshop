"""Independent finite disk control. Integers give rigorous downward rounding."""
from fractions import Fraction as F


def check(radius):
    points = [(u,v) for u in range(-radius,radius+1)
              for v in range(-radius,radius+1) if u*u+v*v < radius**2]
    disk = set(points)
    n = len(points)
    rows = [[j for j,(a,b) in enumerate(points) if (a-x,b-y) in disk]
            for x,y in points]
    one = F(sum(map(len,rows)),n*n)
    assert one > F(7,12)
    assert 2*min(map(len,rows)) < n
    assert all(i in rows[j] for i,row in enumerate(rows) for j in row)
    scale = 10**12
    survival = [scale]*n
    # A nonzero subsolution certifies infinite survival on this finite disk.
    for _ in range(80):
        k = [sum(survival[j] for j in row)//n for row in rows]
        survival = [(2*scale-p)*p//scale for p in k]
    seed = [v*99//100 for v in survival]
    for row,bound in zip(rows,seed):
        p = sum(seed[j] for j in row)
        assert p*(2*n*scale-p) >= bound*n*n*scale
    assert 7*sum(seed) > 2*n*scale
    print(n, "states, exact mean one-contact chance", one,
          "certified mean survival at least", F(sum(seed),n*scale))


if __name__ == "__main__":
    for r in (6, 9, 12):
        check(r)
