"""Exact finite-founder check. Standard library plus the public kit_vocab.py."""
from fractions import Fraction as F
from itertools import product
from math import comb, prod
from kit_vocab import ALL, CAP, fee, live, span

D = 15
SITES = 256
SCALE = 10**40
O = ALL
C = CAP


def weights():
    profiles = list(product(*(range(w+1) for w in ALL)))
    w = {a: 1+live(a, SITES)-fee(a) for a in profiles}
    count = {a: prod(comb(n, i) for i, n in zip(a, ALL)) for a in profiles}
    assert sum(count.values()) == 1 << D
    assert all(v > 0 for v in w.values())
    winners = [a for a in profiles if w[a] > w[O]]
    assert all((a in winners) == (a[0] == 1 and a[-1] == 0) for a in profiles)
    assert sum(count[a] for a in winners) == 64
    assert all(w[a] < F(988, 1000)*w[O] for a in profiles if a != O and a not in winners)
    assert min(w[a] for a in winners) > F(1025, 1000)*w[O]
    assert all(w[a] < F(99, 100)*w[C] for a in profiles if a != C)
    assert w[C] > F(109, 100)*w[O]
    print("spanning probabilities O, min winning, C:",
          *(float(x) for x in (span(O, SITES), min(span(a, SITES) for a in winners), span(C, SITES))))
    assert min(span(a, SITES) for a in winners) == span(C, SITES)
    assert span(O, SITES) < F(13, 10000) and span(C, SITES) > F(164, 1000)


def walk():
    # Conditional on one neutral wiring substitution having fixed.
    q = [[F(0)]*D for _ in range(D)]
    for k in range(1, D+1):
        row = q[k-1]
        if k < D:
            row[k] = F(k*(D-k), D*(D-1))
        if k > 1:
            row[k-2] = F(k*(k-1), D*(D-1))
        row[k-1] = 1-sum(row)
        assert all(x >= 0 for x in row)
        if k > 1:
            assert comb(D,k)*row[k-2] == comb(D,k-1)*q[k-2][k-1]
    return q


def solve(a, v):
    n = len(v)
    rows = [list(r)+[x] for r, x in zip(a,v)]
    for j in range(n):
        p = rows[j][j]
        rows[j] = [x/p for x in rows[j]]
        for i in range(n):
            if i != j:
                c = rows[i][j]
                rows[i] = [x-c*y for x, y in zip(rows[i], rows[j])]
    out = [r[-1] for r in rows]
    assert [sum(x*y for x, y in zip(r, out)) for r in a] == v
    return out


def neutral(q):
    # The first data substitution follows a geometric count of wire changes.
    mat = [[2*int(i == j)-q[i][j] for j in range(D)] for i in range(D)]
    p = solve(mat, [F(1,D)]+[F(0)]*(D-1))
    answer = sum(comb(6,j)*p[7+j] for j in range(7))
    print("neutral first behavioural substitution is protective:", float(answer))
    return answer, p[7]


def multiply(a, b, up):
    # Entrywise directed rounding. All factors nonnegative.
    cols = list(zip(*b))
    return [[(sum(x*y for x, y in zip(r, c))+up*(SCALE-1))//SCALE
             for c in cols] for r in a]


def one_target(q, size, attempts, up, accept=F(1,41)):
    # Kill only on a marked proposal for this target. Each improving
    # direction uses the specified conservative fixation floor.
    t = [[F(i == j)+(q[i][j]-int(i == j))/(2*size)
          for j in range(D)] for i in range(D)]
    t[0][0] -= accept/(2*D)
    assert all(x >= 0 for r in t for x in r)
    a = [[(x.numerator*SCALE+up*(x.denominator-1))//x.denominator
          for x in r] for r in t]
    v = [[SCALE] for _ in range(D)]
    k = attempts
    while k:
        if k % 2:
            v = multiply(a, v, up)
        a = multiply(a, a, up)
        k //= 2
    return [1-F(row[0], SCALE) for row in v]


def block_bound(q, n, length):
    lo = one_target(q, n, length, True)
    hi = one_target(q, n, length, False)
    assert all(0 < a <= b < 1 for a, b in zip(lo, hi))
    # At the first mark at most seven eligible vectors are columns,
    # including the marked one, since the eligible family has rank seven.
    cap = 7 + 57*max(hi[1:])
    hit = 64*min(lo)/cap
    assert 0 < hit < 1
    return hit


def first_wire(q):
    # Independent check of the expected first arrival of a column before
    # accounting for the final data proposal. Units are fixed wire edits.
    a = [[int(i == j)-q[i][j] for j in range(1,D)] for i in range(1,D)]
    return solve(a, [F(1)]*(D-1))[6]


def fixation(n, r):
    if r == 1:
        return F(1,n)
    return (1-r)*r**(n-1)/(1-r**n)


def main():
    weights()
    q = walk()
    p, one = neutral(q)
    print("neutral target C alone", float(one), one)
    print("neutral fraction", p)
    assert p < F(421, 10**12) and one < F(113, 10**12)
    assert 35850 < first_wire(q) < 35851
    print("mean neutral wire edits to put C in a column from weight 8", float(first_wire(q)))
    for n in (2, 4, 17, 128):
        for r in (F(3,5), F(1), F(7,6)):
            assert fixation(n,r) == r**(n-1)*fixation(n,1/r)
    for n in (1536, 2048):
        length = 5*10**6
        hit = block_bound(q,n,length)
        repeats = 60
        t = repeats*length
        leak = t*fixation(n,F(988,1000))/2
        leave = (t+10**9)*fixation(n,F(40,41))
        lower = 1-(1-hit)**repeats-leak-leave
        print("64 winners", n, float(hit), float(leak), float(leave), float(lower))
        if n == 2048:
            assert lower > F(9999, 10000)
    choices = list(product(*(range(i+1) for i in ALL)))
    # Endpoint inequalities are affine after clearing positive denominators.
    assert len(choices) == 270
    for f in (F(24,625), F(1,26), F(77,2000)):
        w = {a: 1+live(a,SITES)-(D-sum(a))*f for a in choices}
        loss = max(w[a]/w[O] for a in choices if a not in (O,C))
        drop = w[O]/w[C]
        print("fee, best losing ratio, drop ratio", f, float(loss), float(drop))
        assert min(w.values()) > 0 and loss < F(99,100) and drop < F(988,1000)
    n = 4096
    t, h = 5*10**9, 10**12
    miss = 1-one_target(q,n,t,True,F(12,1000))[7]
    leak = t*fixation(n,F(99,100))/2
    leave = (t+h)*fixation(n,F(988,1000))
    lower = 1-miss-leak-leave
    print("unique target", n, *map(float,(miss, leak, leave, lower)))
    assert 0 < miss < F(6,10**8) and leak < F(4,10**11) and leave < F(5,10**12)
    assert lower > F(9999999,10**7)
    stationary = F(D,2**D-1)
    wrong = (2**D-1)*F(988,1000)**(n-1)
    assert wrong < F(1,10**16) and lower-stationary > F(9995,10000)
    print("equilibrium chance of a specific column", stationary, "wrong rule bound", float(wrong))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
