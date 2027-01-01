"""KIT_SEED.md. Exact finite Markov chains and numerical scaling controls."""
from fractions import Fraction as Q
from math import sqrt, exp, expm1
from kit_kin import step


def newborn(n, j, m, k):
    x, s = Q(j,n), Q(m,n)
    a,b,c = step(k, x, s/2, 1-x-s)
    return a, 2*b, c


def potential(n, m, k):
    return Q(7,3)*Q(121,322)*(1-k)**2*(m*m+Q(25,3)*m)/n


def solve(rows):
    # Exact elimination for absorption probabilities on transient states.
    for i, row in enumerate(rows):
        assert row[i]
        a = row[i]
        for l in range(i,len(row)):
            row[l] /= a
        for j,other in enumerate(rows):
            if i == j or not other[i]:
                continue
            b = other[i]
            for l in range(i,len(row)):
                other[l] -= b*row[l]
    return [row[-1] for row in rows]


def hitting(n, k, threshold):
    states = [(j,m) for j in range(threshold) for m in range(n-j+1) if j+m]
    index = {s:i for i,s in enumerate(states)}
    rows = []
    for i,(j,m) in enumerate(states):
        row = [Q(0)]*(len(states)+1)
        row[i] = Q(1)
        for dead, count in enumerate((j,m,n-j-m)):
            if not count:
                continue
            for born,p in enumerate(newborn(n,j,m,k)):
                dest = (j+(born==0)-(dead==0),m+(born==1)-(dead==1))
                prob = Q(count,n)*p
                if dest[0] == threshold:
                    row[-1] += prob
                elif sum(dest):
                    row[index[dest]] -= prob
        rows.append(row)
    orig = [r[:] for r in rows]
    h = solve(rows)
    assert all(0 <= a <= 1 for a in h)
    assert all(sum(a*b for a,b in zip(r,h)) == r[-1] for r in orig)
    return dict(zip(states,h))


def finite():
    checked = 0
    for n in (2,5,12,21):
        for k in (Q(0),Q(5,8),Q(3,4),Q(9,10),Q(1)):
            first = hitting(n,k,1)
            macro = hitting(n,k,(n+9)//10)
            for m in range(1,n+1):
                s = Q(m,n)
                a,b,c = newborn(n,0,m,k)
                assert a == (55*(1-k)*s)**2/((140+Q(55,2)*s)*(140+(Q(55,2)-110*k)*s))
                assert 2*a+b == 110*s/(140+Q(55,2)*s)
                keep = sum(p*Q(count,n)*potential(n,m+(born==1)-(dead==1),k)
                           for born,p in [(1,b),(2,c)] for dead,count in [(1,m),(2,n-m)])
                assert a+keep <= potential(n,m,k)
                assert macro[0,m] <= first[0,m] <= potential(n,m,k)
                assert (macro[0,m] == 0) == (k == 1)
                checked += 1
            if k == Q(9,10):
                assert n <= 10 or macro[1,0] >= Q(569,4032)
                for j in range(1,(n+9)//10):
                    for m in range(n-j+1):
                        a = newborn(n,j,m,k)[0]
                        assert j*(1-a) <= Q(3463,4032)*(n-j)*a
            if n==21:
                print("N=21, k", k, "from 2 mixed vs 1 intact:", *(float(macro[t]) for t in [(0,2),(1,0)]))
    assert 31000*potential(40000,2,Q(9,10)) < Q(569,4032)
    assert potential(40000,2,Q(9,10)) == Q(3751,828000000)
    print(checked, "exact isolated starts checked")


def first_numeric(n,m,k):
    # No-hit probability R_i from i mixed slots has R_0=1.
    # Solve for R_i/R_(i-1) backwards, omitting all self-loops.
    result = 1.
    ratio = 0.
    for i in range(n,0,-1):
        s = i/n
        Z = 140+27.5*s
        a = (55*(1-k)*s)**2/(Z*(140+(27.5-110*k)*s))
        b = 110*s/Z - 2*a
        up,down = (1-s)*b, s*(1-a-b)
        ratio = down/(a+down+up*(1-ratio))
        if i <= m:
            result *= ratio
    return 1-result


def asymptotic(k, c, j=0):
    survival = 0 if k <= 5/8 else 1-5/(8*k)
    rate = 121/336*(1-k)**2*c*c
    return -expm1(-rate), 1-(1-survival)**j*exp(-rate*survival)


def comparison():
    for k in (Q(5,8),Q(3,4),Q(9,10)):
        first = hitting(21,k,1)
        assert max(abs(first_numeric(21,m,float(k))-float(first[0,m])) for m in range(1,22)) < 1e-12
    best = (5+sqrt(345))/32
    for k in (5/8,best,.75,.9,.99,1.):
        a,b = asymptotic(k,10)
        print(f"k={k:.8f}, c=10, first={a:.8f}, establish={b:.8f}")
    for k in (.75,.9):
        for n in (400,10000,250000):
            p = first_numeric(n,10*int(sqrt(n)),k)
            print(f"first JJ, k={k}, N={n}: {p:.8f} vs {asymptotic(k,10)[0]:.8f}")
        assert abs(p-asymptotic(k,10)[0]) < .01


if __name__ == "__main__":
    finite()
    comparison()
