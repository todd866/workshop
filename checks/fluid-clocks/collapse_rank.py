"""Exact controls for COLLAPSE_RANK.md. No continuum simulation or PDE proof."""
from fractions import Fraction as Q


def integral(a, b, lo, hi):
    """Integral of (a/R + b)^2 R^2 dR from lo to hi, with rational endpoints."""
    return (a*a*(hi-lo) + a*b*(hi**2-lo**2) + b*b*(hi**3-lo**3)/3)


def shell_checks():
    cases = 0
    for rho in (Q(1, 4), Q(1, 9), Q(1, 16), Q(1, 25)):
        for step in range(1, 33):
            r = rho**step
            # U_r = 1/max(R,r); U_0 = 1/R, both cut off beyond R=1.
            assert integral(1, -1/r, 0, r) == r/3
            outer = integral(1, -1/r, rho*r, r)
            inner = integral(0, 1/(rho*r)-1/r, 0, rho*r)
            assert inner > 0 and outer > 0
            assert outer + inner == r*(1-rho)**2/3
            assert outer == (1-rho)*(outer+inner)
            # One rescaled function reconstructs all increments exactly.
            for j in range(1, 49):
                y = Q(j, 32)
                raw = 1/max(r*y, r*rho) - 1/max(r*y, r)
                assert r*raw == 1/max(y, rho) - 1/max(y, Q(1))
                cases += 1
    print(cases, "rational rescalings in 128 non-orthogonal radial examples")


def two_readers():
    # The readers see only their current shell's squared norm divided by
    # its radius. The driver supplies successive fields, never h to the latch.
    rho = Q(1, 64)
    low, high = Q(9, 16)**2/8, Q(11, 16)**2/8
    for split in (2, 3, 5):
        for steps in (11, 24, 57):
            index = list(range(split))
            armed = [False]*split
            ticks = []
            for j in range(60):
                r = rho**j
                for i in range(steps, 0, -1):
                    h = r*Q(i, steps)
                    for reader in range(split):
                        k = index[reader]
                        window = rho**k
                        lo, hi = window/8, window/4
                        mid = max(lo, min(h, hi))
                        level = (integral(0, 1/h, lo, mid)
                                 + integral(1, 0, mid, hi))/window
                        if level >= low:
                            armed[reader] = True
                        if armed[reader] and level >= high:
                            assert k == j and r*rho < h < r
                            ticks.append(reader)
                            index[reader] += split
                            armed[reader] = False
            assert ticks == [j % split for j in range(60)]
    print("540 interleaved threshold events on radial controls")


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def projection_checks():
    # The unit vectors x_i have one shared large entry and a different
    # private coordinate each. Adjacent vectors need not be orthogonal.
    cases = 0
    for n in (3, 5, 8, 12):
        for q in (Q(1, 10), Q(1, 4), Q(1, 2), Q(3, 4)):
            b, common = 2*q/(1+q*q), (1-q*q)/(1+q*q)
            inputs = [[common]+[b*int(i == j) for j in range(n)] for i in range(n)]
            assert dot(inputs[0], inputs[1]) == common**2 > 0
            # Rational Householder bases, including dense changes of basis.
            for shift in range(4):
                v = [Q(1+(j+shift) % 5) for j in range(n+1)]
                basis = [[int(i == j)-2*v[i]*v[j]/dot(v, v)
                          for j in range(n+1)] for i in range(n+1)]
                assert all(dot(a, c) == int(i == j)
                           for i, a in enumerate(basis) for j, c in enumerate(basis))
                coeff = [[dot(x, e)**2 for e in basis] for x in inputs]
                for d in range(n+2):
                    err2 = max(1-sum(row[:d]) for row in coeff)
                    assert err2 >= 0
                    # Round up the exact squared error to a rational tolerance.
                    eps = next(Q(j, 32) for j in range(33) if Q(j, 32)**2 >= err2)
                    assert n*max(0, b-eps)**2 <= d
                    # Independent check of the unrounded inequality via
                    # n*(b²+err²)-d <= 2*n*b*sqrt(err²) when err <= b.
                    if err2 <= b*b:
                        assert max(0, n*(b*b+err2)-d)**2 <= 4*n*n*b*b*err2
                    assert sum(sum(e[1:][i]**2 for e in basis[:d]) for i in range(n)) <= d
                    cases += 1
    print(cases, "rational projection and rank checks")


if __name__ == "__main__":
    shell_checks()
    projection_checks()
    two_readers()
