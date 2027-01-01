"""Finite exact checks and limiting calculation for CLOCK_ASSEMBLY.md."""
from fractions import Fraction as F
from itertools import product, permutations
from math import comb, cos, pi

Q = F(1, 2)
CONTRAST = (F(1, 4), F(1, 2), F(3, 4))


def moments(n, degree):
    # A[h] = E |sum(exp(i theta_j))|^(2h). For B(z)=sum z^h/(h!)^2,
    # differentiate B^n and compare coefficients in B (B^n)'=n B' B^n.
    A = [1]
    for h in range(1, degree+1):
        val, choose = 0, 1
        for j in range(1, h+1):
            choose = choose*(h+1-j)//j
            val += ((n+1)*j-h)*choose**2*A[h-j]
        u, rem = divmod(val, h)
        assert rem == 0 and u > 0
        A.append(u)
    return A


def direct_moments(n, degree):
    # Independent recursion adding one random phasor at a time.
    A = [1]+[0]*degree
    for _ in range(n):
        A = [sum(comb(h, j)**2*A[h-j] for j in range(h+1))
             for h in range(degree+1)]
    return A


def finite(n, m, k2, q, A):
    # W=(b + v|sum phasors|^2)/d. All terms nonnegative.
    a = q*k2/2
    v = a.numerator
    d = a.denominator*n*(n-1)
    b = d-n*v

    def weight(h, shift):
        return sum(comb(h, j)*b**(h-j)*v**j*A[j+shift] for j in range(h+1))

    z = weight(m, 0)
    previous = weight(m-1, 0)
    r2 = F(weight(m, 1), n*n*z)
    share = 1-(1-q)*F(d*previous, z)
    # Contract a distinguished reuse relay before summing the others.
    num = (1-k2/(2*(n-1)))*previous + k2*weight(m-1, 1)/(2*n*(n-1))
    assert q*d*num/z == share
    return F(z, d**m), (n*r2-1)/(n-1), share


def raw_relay(x, y, k, q):
    # Sum both binary readings, both signs and both routes.
    result = 0
    for u, v, s, t in product((-1, 1), repeat=4):
        result += ((1+u*x)*(1+v*y)*(1+k*s*u)*
                   (1+k*v*((1-q)*t+q*s)))/16
    return result


def table(order, k, q):
    phi = [2*pi*j/order for j in range(order)]
    return [sum(raw_relay(cos(p), cos(z-p), k, q) for p in phi)/order for z in phi]


def direct_grid(n, m, k, q):
    # More than m grid points integrate all harmonics of W^m.
    order = m+2
    w = table(order, k, q)
    vals = 0
    for rest in product(range(order), repeat=n-1):
        angles = (0,)+rest
        t = sum(w[(i-j) % order] for i, j in permutations(angles, 2))/(n*(n-1))
        vals += t**m
    return vals/order**(n-1)


def triangle(k, q):
    w = table(4, k, q)
    tree = sum(w[i]*w[j] for i, j in product(range(4), repeat=2))/16
    closed = sum(w[i]*w[j]*w[(-i-j) % 4] for i, j in product(range(4), repeat=2))/16
    assert abs(tree-1) < 1e-12
    assert abs(closed-1-(q*k*k/2)**3/4) < 1e-12


def bessel_mean(h):
    # I1(h)/I0(h) for h in [0,4].
    term = den = num = 1.
    for j in range(1, 41):
        term *= (h/(2*j))**2
        den += term
        num += term/(j+1)
    return h*num/(2*den)


def limit(ell, k2, q):
    a = float(q*k2/2)
    if ell*a <= 1:
        return 0., float(q)
    lo, hi = 0., 2*ell*a
    assert hi <= 4
    for _ in range(70):
        h = (lo+hi)/2
        r = bessel_mean(h)
        if 2*ell*a*r > h*(1+a*r*r):
            lo = h
        else:
            hi = h
    r2 = bessel_mean(hi)**2
    return r2, float(q)*(1+float(k2)*r2/2)/(1+a*r2)


def local_balance():
    # Binary phase control for the collapsed *dynamics*. Resample one
    # oscillator or one relay, with independent prior proposals.
    edges = list(product(((0, 1), (0, 2), (1, 2)), (0, 1)))
    coords = [(-1, 1)]*3 + [edges]*2
    b, q = F(3, 8), F(1, 3)

    def base(i, x):
        return Q if i < 3 else (q if x[1] else 1-q)/3

    def score(z):
        w = F(1)
        for (i, j), route in z[3:]:
            w *= 1+route*b*z[i]*z[j]
        return w

    def mass(z):
        p = score(z)
        for i, x in enumerate(z):
            p *= base(i, x)
        return p

    count = 0
    for z in product(*coords):
        for i, choices in enumerate(coords):
            for x in choices:
                y = z[:i]+(x,)+z[i+1:]
                fwd = mass(z)*base(i, x)*min(1, score(y)/score(z))
                rev = mass(y)*base(i, z[i])*min(1, score(z)/score(y))
                assert fwd == rev
                count += 1
    print(f"{count} one-coordinate detailed balance checks passed.")


def bank():
    # Independent numerical control at mean degree 16, k^2=3/4, q=1/2.
    r2, _ = limit(8, F(3, 4), Q)
    h = 3*r2**0.5/(1+3*r2/16)
    assert 0 < h < 2
    labels = [t*k for k in range(1, 600, 2) for t in (1, 2)]

    def values(top):
        from math import exp
        v = [1.0]*(top+2)
        v[-1] = 0.
        for j in range(top, 0, -1):
            v[j] = h/(2*j+h*v[j+1])
        for j in range(2, top+1):
            v[j] *= v[j-1]
        pts = [2*pi*j/256 for j in range(256)]
        z = sum(exp(h*cos(t)) for t in pts)
        for k in range(13):
            y = sum(exp(h*cos(t))*cos(k*t) for t in pts)/z
            assert abs(y-v[k]) < 1e-13
        return 2*sum(v[j]**4 for j in labels)/(len(labels)+sum(v[2*j]**2 for j in labels))

    eta = values(2440)
    assert abs(eta-values(3000)) < 1e-15
    assert 0 < eta < 0.001
    assert F(9*600**2, 128)*F(19, 3) == F(320625, 2)
    print(f"Field h={h:.9f}. Untimed translation fraction {eta:.10f}.")


def transport():
    from math import exp, prod
    # Compare the phase integral with the closed Fourier walk formula.
    # A fourth-order grid per vertex is exact for cycles of degree two.
    a, spread = 3/16, 2
    omegas = [1., 2., 3., 1.]
    for length in [2, 3, 4]:
        ring = [(j, (j+1) % length) for j in range(length)]
        for defect, shift in product([0.5, 1., 1.5], [0., 0.5, pi]):
            D = [omegas[j]/omegas[i] for i, j in ring]
            D[0] *= defect
            offsets = [i*i-j*j for i, j in ring]
            offsets[0] += shift
            v = [exp(-spread**2*(d*omegas[i]/omegas[j]-1)**2/2)
                 for (i, j), d in zip(ring, D)]
            z = 0.
            for rot in product([0., pi/2, pi, 3*pi/2], repeat=length):
                z += prod(1+a*f*cos(rot[i]-rot[j]-t)
                          for (i, j), f, t in zip(ring, v, offsets))
            z /= 4**length
            assert abs(z-1-2*(a/2)**length*prod(v)*cos(shift)) < 1e-12
            assert (abs(z-1-2*(a/2)**length) < 1e-12) == (defect == 1 and shift == 0)
    print("27 phase and frequency transport checks passed.")


def main():
    transport()
    local_balance()
    bank()
    for n in range(2, 11):
        assert moments(n, 16) == direct_moments(n, 16)
    for q in (F(0), F(1, 3), Q, F(1)):
        for k in (F(1, 3), F(4, 5)):
            triangle(float(k), float(q))
            for n in (2, 3, 4):
                for m in range(1, 5):
                    z, _, s = finite(n, m, k*k, q, moments(n, m+1))
                    assert abs(direct_grid(n, m, float(k), float(q))-float(z)) < 1e-11
                    assert (z > 1) == (m > 1 and q > 0)
                    assert (s > q) == (m > 1 and 0 < q < 1)
    print("9 moment controls, 8 fixed triangle/tree controls, 96 raw phase grids passed.")
    print("16 legs per site on average. Baseline probability of reuse 1/2.")
    print("N     k^2    pair cosine    fraction reusing")
    for n in (8, 16, 32, 64):
        A = moments(n, 8*n+1)
        for k2 in CONTRAST:
            z, pair, s = finite(n, 8*n, k2, Q, A)
            assert z > 1 and 0 < pair < 1 and Q < s < 1
            print(f"{n:<5} {str(k2):<6} {float(pair):.8f}     {float(s):.8f}")
    for k2 in CONTRAST:
        pair, s = limit(8, k2, Q)
        print(f"lim   {str(k2):<6} {pair:.8f}     {s:.8f}")


if __name__ == "__main__":
    main()
