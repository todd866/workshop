"""Exact four-state competition checks, using rational polynomial arithmetic."""
from fractions import Fraction as Q
from itertools import product


def N(a, b):
    return (96+92*a+20*b+30*a*b-22*b*b-2*a*a
            -6*(a**3+b**3)-3*a*b*(a+b))


def D(a, b):
    return (1440+1164*(a+b)+716*a*b+142*(a*a+b*b)-50*(a**3+b**3)
            +42*a*b*(a+b)-8*(a**4+b**4)-12*a*b*(a*a+b*b)-8*a*a*b*b)


def E(a, b):
    return (576+356*(a+b)+150*a*b-6*(a*a+b*b)
            -18*(a**3+b**3)-9*a*b*(a+b))


def rows(a, b):
    k = 2-a-b
    return [[0, 4+2*a, 4+2*b, k],
            [4+4*a, 0, 0, 4+2*b],
            [4+4*b, 0, 0, 4+2*a],
            [4*k, 4+4*b, 4+4*a, 0]]


def det(m):
    if not m:
        return 1
    return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in m[1:]])
               for i, x in enumerate(m[0]))


def verify(a, b):
    w = rows(a, b)
    d = list(map(sum, w))
    m = [[d[i] if j == i else -x for j, x in enumerate(row)] for i, row in enumerate(w)]
    p = [det([row[:i]+row[i+1:] for row in m[:i]+m[i+1:]]) for i in range(4)]
    for j in range(4):
        assert sum(p[i]*m[i][j] for i in range(4)) == 0
    assert 4*(p[0]-p[1]+p[2]-p[3]) == 16*N(a, b)
    assert 4*(p[0]+p[1]-p[2]-p[3]) == 16*N(b, a)
    assert sum(p) == 4*E(a, b)
    assert sum(x*y for x, y in zip(d, p)) == 16*D(a, b)


def advantage(a, b, H, same, mixed):
    # Positive sign means type zero beats type a. b is the random partner.
    c = 15 if H is D else 6
    return (same*(H(a, a)-c*N(a, a))*H(0, b)*H(a, b)
            +c*mixed*(N(0, b)*H(a, b)-N(a, b)*H(0, b))*H(a, a))


def coeff(f, n):
    # Sample the transformed polynomial at 0,...,n, then recover its
    # coefficients from the forward differences in the binomial basis.
    v = [f(i) for i in range(n+1)]
    c, basis = [Q(0)]*(n+1), [Q(1)]
    for j in range(n+1):
        for i, x in enumerate(basis):
            c[i] += x*v[0]
        v = [y-x for x, y in zip(v, v[1:])]
        basis = [(x-j*y)/(j+1) for x, y in zip([Q(0)]+basis, basis+[Q(0)])]
    return c


def transform(f, n, m):
    # Integer powers over the positive quadrant encode Bernstein signs.
    data = [coeff(lambda y: (1+x)**n*(1+y)**m*f(Q(x, 1+x), Q(y, 1+y)), m)
            for x in range(n+1)]
    return [coeff(lambda x: data[x][j], n) for j in range(m+1)]


def beats(H, s, m, a, t, incumbent):
    # Mutant x = a*t vs incumbent a, at either endpoint of their competition.
    x = a*t
    u = N(x, x)*H(a, a)-N(a, a)*H(x, x)
    if incumbent:
        return s*u*H(x, a)+m*(N(x, a)*H(a, a)-N(a, a)*H(x, a))*H(x, x)
    return s*u*H(a, x)+m*(N(x, x)*H(a, x)-N(a, x)*H(x, x))*H(a, a)


def fitness(x, y, H=D):
    return Q(N(x, y), H(x, y))


def gap(x, a, b, r, H=D):
    return (r*(fitness(x, x, H)-fitness(a, a, H))
            +(1-r)*(fitness(x, b, H)-fitness(a, b, H)))


def check_continuum():
    for a, b in product(range(5), repeat=2):
        verify(a, b)
    for f in (N, D, E):
        assert all(x > 0 for col in transform(f, 4, 4) for x in col)
    # At each threshold compare zero to the largest trait a with b<=a.
    # After b=a*t degrees in a,t are at most 12,8 respectively.
    for H, same, mixed in [(D, 5, 14), (E, 49, 10)]:
        tab = transform(lambda a, t: advantage(a, a*t, H, same, mixed), 12, 8)
        assert all(x >= 0 for col in tab for x in col)
        assert all(x > 0 for col in tab for x in col[2:-1])
        assert tab[0][-1] > 0
        assert (tab[-1][-1] == 0) == (H is D)
        c = 15 if H is D else 6
        assert all(x > 0 for x in coeff(
            lambda z: (1+z)**4*(H(Q(z, 1+z), Q(z, 1+z))
                                  -c*N(Q(z, 1+z), Q(z, 1+z))), 4)[1:])
        s, m = (1, 3) if H is D else (49, 10)
        # Small positive mutant a against resident 0. The linear term
        # vanishes at these thresholds and the quadratic one favours 0.
        rare = coeff(lambda z: (1+z)**8*advantage(Q(z, 1+z), 0, H, s, m), 8)
        assert rare[:2] == [0, 0] and min(rare[2:]) > 0
        print(H.__name__, 'zero against maximal, rare-mutant boundary passed')
        rectangles = [(Q(1), Q(1, 2)), (Q(1, 2), Q(0))] if H is D else [(Q(1), Q(0))]
        for top, low in rectangles:
            for incumbent in (True, False):
                tab = transform(lambda a, t: beats(
                    H, s, m, top*a, low+(1-low)*t, incumbent), 12, 8)
                assert all(x >= 0 for col in tab for x in col)
                assert tab[0][2] > 0 and tab[0][-1] > 0
            print(H.__name__, 'strict improvement to fraction >=', low, 'from a <=', top)


def corrector(a, b, H):
    # h[0] = 0. For loading of the first tray the unnormalised reward
    # is +4, -4, +4, -4. Joint seals change neither net load directly.
    w = rows(a, b)
    d = list(map(sum, w))
    rate = fitness(a, b, H)
    rhs = [(4 if i % 2 == 0 else -4)-rate*(d[i] if H is D else 4)
           for i in range(4)]
    M = [[d[i] if j == i else -x for j, x in enumerate(row)] for i, row in enumerate(w)]
    B = [row[1:] for row in M[1:]]
    h = [Q(0)] + [Q(det([row[:k]+[rhs[i+1]]+row[k+1:] for i, row in enumerate(B)]),
                     det(B)) for k in range(3)]
    for i in range(4):
        assert sum(M[i][j]*h[j] for j in range(4)) == rhs[i]
    assert max(h)-min(h) <= 2
    return h


def run():
    check_continuum()
    half = Q(1, 2)
    r = Q(1, 4)
    for a, b in product((0, half, 1), repeat=2):
        for H in (D, E):
            corrector(a, b, H)
        print(a, b, 'per move', fitness(a, b), 'per five attempts', fitness(a, b, E))
    assert fitness(1, 0) == Q(15, 224) and fitness(0, 1) == Q(11, 336)
    for a, x in [(1, 0), (1, half), (half, 0)]:
        margins = [gap(x, a, b, r) for b in (a, x)]
        print(a, 'to', x, 'endpoints', *margins)
        if (a, x) == (1, 0):
            assert margins[0] == -Q(1, 2240) and margins[1] > 0
        else:
            assert min(margins) > Q(1, 20000)
        assert all(gap(x, a, b, r, E) < -Q(1, 200) for b in (a, x))
    for b in (0, half, 1):
        assert gap(half, 1, b, r) > Q(1, 800)
        assert gap(0, half, b, r) > (-Q(1, 500) if b == 1 else Q(1, 20000))
        assert gap(1, half, b, r, E) > Q(1, 250)
        assert gap(1, 0, b, r, E) > Q(1, 250)
    assert 2*(Q(3, 10**6)+Q(3, 200000)) < Q(1, 20000)
    # Ordered filling through one intermediate, 00 -> 10 -> 11.
    w = [[0, 4, 2], [4, 0, 4], [8, 4, 0]]
    p = [10, 7, 4]
    for i in range(3):
        assert p[i]*sum(w[i]) == sum(p[j]*w[j][i] for j in range(3))
    assert Q(4*(p[0]-p[1]), sum(p[i]*sum(w[i]) for i in range(3))) == Q(3, 41)
    assert Q(p[0]-p[1], sum(p)) == Q(1, 7)


if __name__ == '__main__':
    run()
