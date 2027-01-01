"""Exact phase and work checks for the paid recruitment process, Python 3.10+."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod

from kit_graft import DEAD, EDGES, INDEX, WORDS, charge, move, ready, run, steps

if not __debug__:
    raise RuntimeError("Enable assertions")

# Labels are the eight word rotations in kit_graft.py. Normalising the
# common angle leaves nine equally likely pairs of phase differences.
CLASS = (0,0,1,2,3,3,1,2)
REPS = (0,2,3,4)
PHASES = tuple((0,b,c) for b,c in product(range(3),repeat=2))
# Ignore the old word only after counting its four-fold multiplicity.
STARTS = Counter((i,j) for _,i,j in DEAD)
assert len(STARTS) == 32 and set(STARTS.values()) == {4}
DEN = 32*9
DIRECTIONS = tuple(product((1,-1),repeat=3))
SAME, THIRD, SECOND, FIRST = (1,1,1), (1,1,-1), (1,-1,1), (-1,1,1)


def record(x, start, direction):
    """Per action, 0 for an idle side, 1 or 4 quarter-units otherwise."""
    p = list(start)
    hits, log, used, store, dark = 0, [], [0,0], [0,0], [0,0]
    while hits < 13:
        ok = ready(EDGES,x)
        if not ok:
            break
        j, = ok
        row = [0,0]
        for k,(l,r) in enumerate(EDGES[1:]):
            if j in (l,r):
                row[k] = 4 if p[l] == p[r] else 1
                used[k] += 1
                store[k] += row[k]
                dark[k] += 4-row[k]
        log.append(tuple(row))
        hits += j in EDGES[0]
        x = move(EDGES,x,j)
        p[j] = (p[j]+direction[j]) % 3
    assert len(log) <= 39
    assert all(g+h == 4*n for n,g,h in zip(used,store,dark))
    return x, hits, tuple(log), tuple(store)


def traces():
    cases = {s: {} for s in DIRECTIONS}
    triple, attempts, won = 0, 0, 0
    for t,(a,b) in product(INDEX, STARTS):
        x = (t,a,b)
        attempts += 1
        end = charge(x)
        assert (end is not None) == run(x)[0]
        logs = {}
        for sign in cases:
            records = [record(x,p,sign) for p in PHASES]
            assert all((s if h == 13 else None) == end for s,h,_,_ in records)
            paths = logs[sign] = [r[2] for r in records]
            assert len({len(z) for z in paths}) == 1
            # Mean useful output on EACH side conditional on the words.
            for side in range(2):
                count = sum(bool(z[side]) for z in paths[0])
                assert sum(r[3][side] for r in records) == 2*count*len(records)
            if end is not None:
                cases[sign][x] = (end[1:], [r[3] for r in records])
        n = len(logs[SAME][0])
        for size in (1,2,3):
            for k in range(n-size+1):
                law = [Counter(z[k:k+size] for z in logs[s]) for s in cases]
                if size < 3:
                    assert all(row == law[0] for row in law)
                elif law[0] != law[1]:
                    triple += 1
        # Even on a single link, ignoring idle steps, adjacent pairs agree.
        for side in (0,1):
            seq = [[tuple(e[side] for e in z if e[side]) for z in logs[s]] for s in cases]
            for j in range(len(seq[0][0])-1):
                ref = Counter(z[j:j+2] for z in seq[0])
                assert all(ref == Counter(z[j:j+2] for z in ss) for ss in seq[1:])
        won += end is not None
    assert attempts == 256 and won == 24 and triple > 0
    # LR,RL,RL. Twelve readings on 12. Index 2 in the triple is a vertex.
    assert tuple(WORDS[k] for k in (0,1,1)) == ("LR","RL","RL")
    assert Counter(g for g,_ in cases[SAME][0,1,1][1]) == {30:6,12:3}
    assert Counter(g for g,_ in cases[THIRD][0,1,1][1]) == {24:9}
    print("word pairs and offers", attempts, "successful",won,"unequal triples",triple)
    return cases


def paid(g,price,above):
    # For a price immediately above a boundary, lose the last unit
    # exactly when there was an exact positive multiple.
    ratio = Q(g,4)/price
    k = int(ratio) - int(above and g>0 and ratio.denominator==1)
    assert 0 <= k and k*price <= Q(g,4) <= (k+1)*price
    return k


def packs(data, price, above, compact=False):
    cls = CLASS if compact else tuple(INDEX)
    rows = [Counter() for _ in INDEX]
    for (t,a,b),(end,awards) in data.items():
        for pair in awards:
            offspring = [0]*len(set(cls))
            for start,g in zip(end,pair):
                for cursor in steps(start,paid(g,price,above)):
                    offspring[cls[cursor]] += 1
            rows[t][tuple(offspring)] += 1
    for t,row in enumerate(rows):
        row[(0,)*len(set(cls))] += DEN - sum(row.values())
        assert min(row.values()) > 0
    if not compact:
        return rows
    for t,row in enumerate(rows):
        assert row == rows[REPS[CLASS[t]]]
    return [rows[t] for t in REPS]


def mean(rows):
    return [[sum(n*x[i] for x,n in row.items()) for i in range(len(rows))] for row in rows]


def success(row,p):
    return sum(n*(1-prod((1-q)**j for q,j in zip(p,x))) for x,n in row.items()) / DEN


def certificates(cases):
    # Direction, critical price and weights for equality and the right limit.
    recipes = (
        (SAME, Q(11,9), (19,18,9,9), (45,42,21,22)),
        (THIRD,Q(6,5), (13,12,6,6), (17,16,8,8)),
        (SECOND,Q(17,14), (443,453,417,206,215,209,430,216),
                          (138,143,131,65,68,65,136,68)),
        (FIRST,Q(17,14), (453,443,430,216,209,215,417,206),
                         (143,138,136,68,65,68,131,65)))
    for s,c,growing,shrinking in recipes:
        for above,w in enumerate((growing,shrinking)):
            rows = packs(cases[s],c,above)
            assert rows == packs(cases[tuple(-j for j in s)],c,above)
            if len(w) == 4:
                w = tuple(w[j] for j in CLASS)
            assert 1 <= min(w) <= max(w) <= 10**8
            m = mean(rows)
            v = [sum(a*b for a,b in zip(r,w,strict=True)) for r in m]
            cap = max(sum(a*b for a,b in zip(x,w,strict=True)) for row in rows for x in row)
            assert cap <= 10000
            for a,b in zip(v,w):
                if above:
                    assert 10000*a <= 9999*DEN*b
                else:
                    assert 10000*a >= 10001*DEN*b
            residuals = tuple(z-DEN*q for z,q in zip(v,w))
            print("direction",s,"price",c,"above",above,"cap",cap,"residuals",residuals)
            if (s,above) in ((SAME,0),(THIRD,1)):
                control = (12,39,6,30) if s==SAME else (-63,-24,-12,-12)
                assert residuals == tuple(control[i] for i in CLASS)
    rows = packs(cases[SAME],Q(11,9),False,compact=True)
    for sign,digits in [(1,[12195437898,11603121023,5771880585,5825121117]),
                        (-1,[12195462289,11603144229,5771892129,5825132768])]:
        p = [Q(j,10**13) for j in digits]
        assert all(sign*(success(row,p)-q)>0 for row,q in zip(rows,p))
        print("survival enclosure",sign,digits,"/ 10^13")
    # With the same supply, neither E nor U reproduces by itself.
    assert all(sum(r[j] for j in range(4) if (i==0)==(j==0)) < DEN
               for i,r in enumerate(mean(rows)))


def inherit(cases):
    # State = birth cursor and whether the two old endpoint signs agree.
    # Reversing all signs conjugates the phases. Keep the first sign +.
    # At h=0 each third sign has weight 1/2. At h=1 the third copies
    # one endpoint uniformly. The first two signs are supplied locally.
    ends = []
    for h in (0,1):
        rows = [Counter() for _ in range(16)]
        for d in DIRECTIONS:
            if d[0] < 0:
                continue
            a = int(d[0]!=d[1])
            weight = 1-h + h*sum(s==d[2] for s in d[:2])
            if not weight:
                continue
            for (t,_,_),(end,awards) in cases[d].items():
                for pair in awards:
                    vec = [0]*8
                    for i,(start,g) in enumerate(zip(end,pair)):
                        disagree = d[i+1]!=d[(i+2)%3]
                        for child in steps(start,paid(g,Q(11,9),False)):
                            vec[CLASS[child]+4*disagree] += 1
                    rows[t+8*a][tuple(vec)] += weight
        for row in rows:
            row[(0,)*8] += 576-sum(row.values())
            assert min(row.values()) > 0 and sum(row.values()) == 576
            assert any(sum(xs)>1 for xs in row)
        projected = [rows[i+off] for off in (0,8) for i in REPS]
        for i,row in enumerate(rows):
            assert row == projected[CLASS[i%8]+4*(i//8)]
        ends.append(mean(projected))
    a,b = ends
    assert a[:4] == a[4:] == b[4:] and min(map(min,a))>0
    assert b[:4] == [[2*j for j in row[:4]]+[0]*4 for row in a[:4]]
    print("inheritance rows at h=0, denominator 576",a[:4])
    return a,b


# Polynomials are integer coefficient tuples, constant term first.
def add(*args):
    return tuple(sum(r[k] for r in args if k < len(r))
                 for k in range(max(map(len,args))))


def times(a,b):
    result = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            result[i+j] += x*y
    return tuple(result)


def det(rows):
    # Laplace expansion with memoised column subsets.
    from functools import cache

    @cache
    def minor(cols):
        if not cols:
            return (1,)
        row = rows[len(rows)-len(cols)]
        return add(*(times(((-1)**i,),times(row[j],minor(cols[:i]+cols[i+1:])))
                     for i,j in enumerate(cols)))
    return minor(tuple(range(len(rows))))


def value(f,x):
    return sum(a*x**i for i,a in enumerate(f))


def bounds(f,l,r):
    assert 0 <= l < r
    return tuple(sum(a*(l if (a>0)==lower else r)**i for i,a in enumerate(f))
                 for lower in (True,False))


def crossover(a,b):
    # L(h) = 576(I-M(h)). Cofactors along the first row form a column
    # v with L*v = (det L,0,...,0). Verify this polynomial identity too.
    idx = range(8)
    L = [[(576*(i==j)-a[i][j],a[i][j]-b[i][j]) for j in idx] for i in idx]
    v = [times(((-1)**k,),det([row[:k]+row[k+1:] for row in L[1:]])) for k in idx]
    f = det(L)
    for i in idx:
        z = add(*(times(L[i][j],v[j]) for j in idx))
        assert z == (f if i==0 else (0,)*len(f))
    l,r = Q(57542803768,10**11),Q(57542803770,10**11)
    assert value(f,l)>0>value(f,r)
    assert all(bounds(g,l,r)[0]>0 for g in v)
    for i in idx:
        slope = add(*(times((b[i][j]-a[i][j],),v[j]) for j in idx))
        if i<4:
            assert bounds(slope,l,r)[0]>0
        else:
            assert not any(slope)
    from math import gcd
    print("determinant after removing common positive factor",
          tuple(j//gcd(*f) for j in f[:5]))
    assert not any(f[5:])
    print("strict critical bracket",l,r)


if __name__ == "__main__":
    data = traces()
    certificates(data)
    crossover(*inherit(data))
