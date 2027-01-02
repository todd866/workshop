"""Exact first-step systems for time, events and triangle occupancy."""
from fractions import Fraction as Q
from check_ray_clasp import lump


def solve(rates, r):
    rows = []
    for i in range(7):
        row = [Q(0)]*10
        row[i] = Q(i == 6)
        for rate, edges in zip((Q(1), r), rates[i]):
            for j, n in edges.items():
                row[i] += rate*n
                row[j] -= rate*n
        row[7:] = [Q(1), row[i], Q(i == 4)]
        rows.append(row)
    work = [row[:] for row in rows]
    for i in range(7):
        w = work[i]
        work[i] = [x/w[i] for x in w]
        for j in range(7):
            if j != i:
                work[j] = [x-work[j][i]*y for x,y in zip(work[j], work[i])]
    for row in rows:
        for j in range(7,10):
            assert sum(row[k]*work[k][j] for k in range(7)) == row[j]
    return work[0][7:]


def slope(x):
    return -Q(1,18)+1573*x**2/288+1801*x**3/288+97*x**4/64+x**5/12


if __name__ == "__main__":
    rates = lump()
    l, h = Q(95,1000), Q(96,1000)
    for _ in range(40):
        mid = (l+h)/2
        if slope(mid) < 0:
            l = mid
        else:
            h = mid
    assert slope(l) < 0 < slope(h)
    print("optimum bracket", float(l), float(h))
    for r in [Q(1,1024), Q(1,16), l, h, Q(1)]+[Q(i,100) for i in range(1,101)]:
        t, n, c = solve(rates, r)
        assert t == Q(61,24)+1/(18*r)+1573*r/288+1801*r**2/576+97*r**3/192+r**4/48
        assert n == Q(16,3)+97*r/6+373*r**2/12+49*r**3/4+r**4
        assert c == 1/(18*r)+(1+4*r)/6
        if r.denominator > 100 or r in (Q(1,16), 1):
            print(float(r), float(t), float(n), float(c))
