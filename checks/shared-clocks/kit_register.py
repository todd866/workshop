"""Reproduce KIT_REGISTER.md using exact arithmetic. Python 3.10+, stdlib."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod

if not __debug__:
    raise RuntimeError("run with assertions enabled")

A, B = (0, 1, 2, 6, 8, 11), (0, 1, 6, 7, 9, 11)


def corrector(r):
    """Cyclic affine composition. At zero speed use homogeneous propagation."""
    n = len(r)
    slope, intercept = Q(1), Q(0)
    for a in r:
        slope, intercept = 2*slope/a, (1+2*intercept)/a
    if slope == 1:
        init, flux = Q(1), Q(0)
    else:
        init, flux = intercept/(1-slope), Q(1)
    v = init
    data = []
    for a in r:
        v = (flux+2*v)/a
        data.append(v)
    assert v == init
    factor = n/sum(data)
    b = tuple(a*factor for a in data)
    v = flux*factor
    assert sum(b) == n and min(b) > 0 and -1 <= v <= 6
    assert all(a*b[i]-2*b[i-1] == v for i,a in enumerate(r))
    return v,b


def other_formula(r):
    """Independent integer formula from the sum of weighted backward windows."""
    n = len(r)
    P = prod(r)
    row = []
    for i in range(n):
        t, h = P, 0
        for j in range(n):
            t, rem = divmod(t,r[i-j])
            assert not rem
            h += t << j
        row.append(h)
    return Q(n*(P-2**n),sum(row)), tuple(Q(n*h,sum(row)) for h in row)


def check_words():
    words = repairs = zero = 0
    for n in range(1,11):
        table = {}
        for w in product((1,8), repeat=n):
            v,b = corrector(w)
            assert (v,b) == other_formula(w)
            z,c = corrector(w[::-1])
            assert z == v
            table[w] = v,b,c[::-1]
            zero += v == 0
            words += 1
        for w,(v,b,_) in table.items():
            for j,a in enumerate(w):
                if a == 8:
                    continue
                y = w[:j]+(8,)+w[j+1:]
                z,_,c = table[y]
                assert n*(z-v) == 7*b[j]*c[j] > 0
                repairs += 1
                if z <= 4:
                    assert (4+v/2)/(10+v) < (4+z/2)/(10+z)
                    assert (4+v/3)/(10+v) > (4+z/3)/(10+z)
                elif v <= 4:
                    assert (4+v/2)/(10+v) <= Q(3,7)
    print("words, repairs, zero-speed words",words,repairs,zero)
    assert (words,repairs,zero) == (2046,9217,102)


def expand(mask,m):
    return {m*i+j for i in mask for j in range(m)}


def histogram(a,L):
    return Counter((x-y)%L for x in a for y in a)


def windows(a,L,k):
    # Evaluate only windows containing a defect. All others consist of matches.
    begins = {(i-d)%L for i in a for d in range(k)}
    out = Counter(tuple((i+d)%L in a for d in range(k)) for i in begins)
    out[(False,)*k] += L-len(begins)
    assert sum(out.values()) == L
    return out


def example():
    s,t = [tuple(1 if i in mask else 8 for i in range(256)) for mask in (A,B)]
    v,u = [corrector(w)[0] for w in (s,t)]
    assert v == other_formula(s)[0] and u == other_formula(t)[0]
    assert 3981964 < v*10**6 < 3981965 and 4174068 < u*10**6 < 4174069
    print("256 levels", float(v), float(u), "lag growth", float((4-v)/(10+v)))
    assert histogram(set(A),256) == histogram(set(B),256)
    # A different three-site statistic despite equality for all pairs.
    assert [sum(i+1 in a and i+2 in a for i in a) for a in (A,B)] == [1,0]
    for m in (1,2,3,4,5,6,7,8,12,16,32):
        h = 2**m
        L = 256*h*h
        a,b = expand(A,m),expand(B,m)
        assert len(a) == len(b) == 6*m
        assert histogram(a,L) == histogram(b,L)
        assert windows(a,L,m+1) == windows(b,L,m+1)
        assert windows(a,L,m+2) != windows(b,L,m+2)
        if m >= 7:
            va = Q(18*L,3*L+49*(h**3-1)-126*m)
            vb = Q(18*L,3*L+49*(4*h*h+5*h)-126*m)
            assert va < Q(2,3) < 4 < vb
            assert (4+va/3)/(10+va) > Q(19,48)
            if m == 7:
                print("m=7", L, len(a), float(va), float(vb), float(Q(6*m,L)))


def path():
    # Both start with 38 mismatches. Keep either two adjacent or two
    # antipodal mismatches until the final repairs.
    for pair in ((0,1),(0,19)):
        order = [i for i in range(38) if i not in pair]+list(pair)
        r = [1]*38
        v = [corrector(r)[0]]
        for i in order:
            r[i] = 8
            v.append(corrector(r)[0])
        assert all(a < b for a,b in zip(v,v[1:]))
        onset = next(j for j,u in enumerate(v) if u > 4)
        print("final pair",pair,"first lock",onset,"last four speeds", [round(float(u),8) for u in v[-4:]])
        assert onset == (37 if pair == (0,1) else 36)


if __name__ == "__main__":
    check_words()
    example()
    path()
