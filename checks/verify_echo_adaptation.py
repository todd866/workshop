"""Check one relaxation time against observed chamber ranges. Python 3.10+."""
import csv
import hashlib
import io
import sys
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from zipfile import ZipFile

PERIODS = (12, 24, 48, 96, 192)
SHA = '001ebcd4a41a2dc32140afa6903f4657234a04c55265a4d6eb76621f5730b37e'


def curve(z):
    # Successive increments in units of the first increment.
    d, y = Q(1), [Q(0), Q(1)]
    for _ in range(3):
        d *= 4 / (1 + 6*z + z*z)
        y.append(y[-1] + d)
        z = 4*z / (1+z)**2
    return y


def slopes(bounds, left, right):
    # Every positive separation decreases with z. Relax each independently.
    big, small = curve(left), curve(right)
    lower, upper = [Q(0)], []
    for i, j in combinations(range(5), 2):
        lower.append((bounds[j][0]-bounds[i][1]) / (big[j]-big[i]))
        upper.append((bounds[j][1]-bounds[i][0]) / (small[j]-small[i]))
    return max(lower), min(upper)


def search(bounds, l=Q(0), r=Q(1), depth=0):
    low, high = slopes(bounds, l, r)
    if low > high:
        return None
    if depth >= 24:
        raise ArithmeticError('unresolved interval')
    m = (l+r)/2
    low, high = slopes(bounds, m, m)
    if low <= high:
        b = (low+high)/2
        a = max(x-b*y for (x, _), y in zip(bounds, curve(m)))
        assert all(x <= a+b*y <= w for (x,w),y in zip(bounds,curve(m)))
        return m, a, b
    return search(bounds,l,m,depth+1) or search(bounds,m,r,depth+1)


def sensitivity(cells, s, n, v):
    bounds = [(min(s*x for x in c),max(s*x for x in c)) for c in cells]
    for i in (n-1,n):
        q = Q(i,1000)
        assert bool(search([(x-q,y+q) for x,y in bounds])) == (i==n)
    w = Q(s,50)
    y = [w*a+(1-w)*b for a,b in zip(curve(Q(1,100)),curve(v))]
    assert all(a < b for a,b in zip(y,y[1:]))
    b = max((bounds[j][0]-bounds[i][1])/(y[j]-y[i])
            for i,j in combinations(range(5),2))
    a = max(x-b*t for (x,_),t in zip(bounds,y))
    assert b > 0 and all(x <= a+b*t <= z for (x,z),t in zip(bounds,y))
    print('two modes',w,v,'predicted', [round(float(s*(a+b*t)),5) for t in y])


def audit(path):
    assert hashlib.sha256(Path(path).read_bytes()).hexdigest() == SHA
    seen = {}
    with ZipFile(path) as z:
        for panel in ('2a','2b'):
            with z.open('Data.Figure.'+panel+'.txt') as raw:
                rows = list(csv.DictReader(io.TextIOWrapper(raw),delimiter='\t'))
            for e in sorted({row['Experiment'] for row in rows}):
                group = [row for row in rows if row['Experiment']==e]
                if {int(row['Switch.Period']) for row in group} != set(PERIODS):
                    continue
                cells = [[Q(row['Growth.Rate'])*1000 for row in group
                          if int(row['Switch.Period'])==p] for p in PERIODS]
                means = [sum(v)/len(v) for v in cells]
                ds = [b-a for a,b in zip(means,means[1:])]
                passes = any(all(s*d >= 0 for d in ds) and
                             all(s*x/2 <= s*y <= 4*s*x for x,y in zip(ds,ds[1:]))
                             for s in (1,-1))
                fits = [search([(min(s*x for x in v),max(s*x for x in v))
                                for v in cells]) for s in (1,-1)]
                if e == '11':
                    sensitivity(cells, 1, 22, Q(1,2))
                if e == '12':
                    sensitivity(cells, -1, 6, Q(1,4))
                seen[e] = passes, [bool(f) for f in fits]
                print(e,len(group),seen[e],[(str(m),round(float(a),5),round(float(b),5))
                                            for m,a,b in filter(None,fits)])
    return seen


if __name__ == '__main__':
    results = audit(sys.argv[1])
    assert results == {'11': (False,[False,False]), '25': (True,[True,False]),
                       '47': (False,[True,False]), '12': (False,[False,False]),
                       '16': (False,[True,True])}
