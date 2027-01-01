"""Independent finite checks for CLOCK_PAIRING.md. Standard library only."""
from itertools import product
from math import acosh, cosh, sinh, exp, hypot, factorial, isclose, fsum


def matchings(ids):
    if not ids:
        yield ()
        return
    for j in range(1, len(ids)):
        for rest in matchings(ids[1:j]+ids[j+1:]):
            yield ((ids[0], ids[j]),)+rest


def poly(vs):
    # Centered Laurent polynomial, with center at index len(vs).
    c = [1.]
    for v in vs:
        d = [0.]*(len(c)+2)
        for i, w in enumerate(c):
            d[i] += w
            d[i+1] += 2*v*w
            d[i+2] += w
        c = d
    return c


def counts(n, k):
    u = (n-k)//2
    return factorial(n)**2//(factorial(k)*4**u*factorial(u)**2)


def population(n, j, x):
    r = hypot(j, x)
    R, J, X = cosh(r), cosh(j), cosh(x)
    v = cosh(j+x), cosh(j-x)
    rows = {}
    for k in range(n % 2, n+1, 2):
        rows[k] = poly([R]*k+list(v)*((n-k)//2))
    t = (1+R)/(X+J)
    for k in range(n % 2, n-1, 2):
        p, q = rows[k], rows[k+2]
        assert q[1] < p[1] and q[-2] < p[-2]
        assert q[n]/p[n] >= t*t-1e-12
    def mean(u):
        weights = {k: counts(n, k)*row[u] for k, row in rows.items()}
        return fsum(k*w for k, w in weights.items())/(n*fsum(weights.values()))
    one, half = mean(1), mean(n)
    assert one < n/(2*n-1) < half and half > t/(1+t)
    # Independent exact one-excitation expression via matching variance.
    m = n*n/(2*n-1)
    variance = 2*n*n*(n-1)**2/((2*n-1)**2*(2*n-3))
    assert abs(one-(m-(X*J-R)*variance/(n*J*X-(X*J-R)*m))/n) < 1e-12
    return one, half, rows


def brute(n, j, x):
    # Enumerate every labelled matching with uncentered one-pair spectra.
    gaps = [x+1]*n+[1]*n
    a, b = gaps[0], gaps[-1]
    _, _, expected = population(n, j, x)
    hist = {}
    for edges in matchings(tuple(range(2*n))):
        k = sum(gaps[i] != gaps[l] for i, l in edges)
        hist[k] = hist.get(k, 0)+1
        w = [1.]
        for i, l in edges:
            p, q = gaps[i], gaps[l]
            vals = (exp(p+q), 2*cosh(hypot(j, p-q)), exp(-p-q))
            w = [sum(w[t-h]*z for h, z in enumerate(vals) if 0 <= t-h < len(w))
                 for t in range(len(w)+2)]
        assert all(isclose(y*exp((t-n)*(a+b)), expected[k][t], rel_tol=2e-12)
                   for t, y in enumerate(w))
    assert hist == {k: counts(n, k) for k in expected}
    return sum(hist.values())


def matmul(a, b):
    cols = list(zip(*b))
    return [[fsum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def gibbs(h):
    n = len(h)
    eye = [[float(i == k) for k in range(n)] for i in range(n)]
    val = eye
    for t in range(20, 0, -1):
        val = [[x-y/(64*t) for x, y in zip(row, z)] for row, z in zip(eye, matmul(h, val))]
    for _ in range(6):
        val = matmul(val, val)
    tr = sum(val[i][i] for i in range(n))
    return tr, [[x/tr for x in row] for row in val]


def quantum(a, b, j, mismatch=0.):
    # Two unlike edges. Project to K=2. Keep all coherences at equal
    # bare energy without selecting a measuring time.
    states = [s for s in product([0, 1], repeat=4) if sum(s) == 2]
    levels = [sum((2*u-1)*g for u, g in zip(y, [a, b, a+mismatch, b])) for y in states]
    h = [[0.]*6 for _ in states]
    for i, s in enumerate(states):
        h[i][i] = levels[i]
        for m in [0, 2]:
            if s[m] != s[m+1]:
                z = s[:m]+s[m:m+2][::-1]+s[m+2:]
                h[i][states.index(z)] -= j
    tr, rho = gibbs(h)
    diff = {(s, t): rho[i][k] for i, s in enumerate(states) for k, t in enumerate(states)
            if s != t and abs(levels[i]-levels[k]) < 1e-12 and abs(rho[i][k]) > 1e-14}
    if mismatch:
        assert not diff
        return 0
    r = hypot(a-b, j)
    assert isclose(tr, 2+4*cosh(r)**2, rel_tol=1e-12)
    assert len(diff) == 2
    for mask in range(15):
        # Partial trace of difference, including every proper subset.
        assert all(any(s[i] != t[i] for i in range(4) if not (mask >> i) & 1)
                   for s, t in diff)
    signal = sum(diff.values())
    assert isclose(signal, 2*(j*sinh(r)/r)**2/tr, rel_tol=1e-11)
    return signal


def fixed_reservoir():
    # mu = 2*a. Use the uncentered bond partition sums, independently
    # of the simplified bias and its derivative.
    a, j, mu = 5., 4., 10.
    def bond(p, q):
        return exp(p+q)+2*exp(mu)*cosh(hypot(j, p-q))+exp(2*mu-p-q)
    def ratio(alpha):
        b = a*alpha
        return bond(a,b)**2/(bond(a,a)*bond(b,b))
    lo, hi = 0.2, 0.4
    assert ratio(lo) < 1 < ratio(hi)
    print(f"Reservoir mixed/matched weight at {hi:.1f} and {lo:.1f}: "
          f"{ratio(hi):.10f}, {ratio(lo):.10f}")
    for _ in range(40):
        mid = (lo+hi)/2
        if ratio(mid) > 1:
            hi = mid
        else:
            lo = mid
    assert abs(ratio(mid)-1) < 1e-11
    print(f"Fixed-reservoir crossing b/a = {mid:.10f}, x = {a*(1-mid):.10f}")


def main():
    num = sum(brute(n, 1.25, 0.75) for n in range(2, 6))
    print(f"All {num} labelled matchings for n=2..5 and all excitation coefficients passed.")
    tests = 0
    for j, x in product([.25, 1., 2., 4.], repeat=2):
        X, J, R = cosh(x), cosh(j), cosh(hypot(j, x))
        A, B = X*J-R, R*R-X*X-J*J+1
        assert B > 2*A > 0
        width = acosh(B/(2*A))
        for v in [-2*width, -width/2, 0, width/2, 2*width]:
            mixed = (cosh(v)+R)**2
            same = (cosh(v+x)+J)*(cosh(v-x)+J)
            assert (mixed > same) == (abs(v) < width)
        for n in range(2, 21):
            population(n, j, x)
            tests += 1
        quantum(1+x, 1., j)
    print(f"{tests} population checks, 80 reservoir checks, 16 matrix checks of 15 marginals each.")
    print("j=x=4. Expected fraction of mixed pairs")
    print("n each     K=1           uniform       K=n")
    for n in (2, 4, 8, 16, 32, 64):
        one, half, _ = population(n, 4., 4.)
        print(f"{n:<10} {one:.8f}    {n/(2*n-1):.8f}    {half:.8f}")
    fixed_reservoir()
    j = 4.
    r = hypot(j, j)
    t = (1+cosh(r))/(2*cosh(j))
    print(f"Half-filling lower bound and limit {t/(1+t):.10f}")
    print(f"Four-clock joint contrast {quantum(5, 1, 4):.10f}")
    print(f"Extra mismatch 0.01, exact invariant contrast {quantum(5, 1, 4, .01):.10f}")


if __name__ == "__main__":
    main()
