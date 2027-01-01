"""Clock quench. Run with Python 3.10+ (standard library only).
Decimal proposes eigenvectors. Integer residuals certify the spectral data.
CLOCK_QUENCH.md gives the error bounds and the exact sign-sector map.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from math import comb, factorial

N, S = 24, 10**40
SITE, MARK = 4, 587500
P = F(1, 4)
GEN = F(1, 2**20)
PREFIX = (0, 1, 1, 1, 1, 3, 3, 7, 7, 7, 7, 15)


def block(mask, gamma=GEN, cut=False, lapse=P):
    # Occupation order = fast, relay, slow, slow, relay, fast, ...
    rates = (F(1), lapse, F(3, 4), lapse/2)
    energies, edges = [], []
    for i, x in enumerate(rates):
        y = rates[(i+1) % 4]
        energies.extend([2*(x-1), F(1), 2*(y-1)])
        edges.extend([(x, 1 << i if i%2 == 0 else 0),
                      (y, 1 << i if i%2 else 0),
                      (0 if cut and not i else y, 0)])
    mat = []
    seed = mask
    for i in range(N):
        assert mask == seed ^ PREFIX[i%12] ^ (15 if i>=12 else 0)
        d = energies[i%12] - gamma*(4-2*mask.bit_count())
        mat.append((d, -edges[(i-1)%12][0], -edges[i%12][0]))
        mask ^= edges[i%12][1]
    assert seed == mask
    assert all(row[1] == mat[i-1][2] for i, row in enumerate(mat))
    return mat


def propose(h):
    # Purely a generator. No reliance on floating point for acceptance.
    with localcontext() as ctx:
        ctx.prec = 64
        a = [[D(0)]*N for i in range(N)]
        v = [[D(i == j) for j in range(N)] for i in range(N)]
        for i, (d, left, right) in enumerate(h):
            a[i][i] = D(d)/S
            a[i][i-1] = D(left)/S
            a[i][(i+1)%N] = D(right)/S
        for sweep in range(40):
            changed = False
            for p in range(N):
                for q in range(p+1, N):
                    if abs(a[p][q]) < D("1e-53"):
                        continue
                    changed = True
                    tau = (a[q][q]-a[p][p])/(2*a[p][q])
                    t = (1 if tau >= 0 else -1)/(abs(tau)+(1+tau*tau).sqrt())
                    c = 1/(1+t*t).sqrt()
                    s = t*c
                    a[p][p] -= t*a[p][q]
                    a[q][q] += t*a[p][q]
                    a[p][q] = a[q][p] = D(0)
                    for i in range(N):
                        if i != p and i != q:
                            x, y = a[i][p], a[i][q]
                            a[i][p] = a[p][i] = c*x-s*y
                            a[i][q] = a[q][i] = s*x+c*y
                        x, y = v[i][p], v[i][q]
                        v[i][p], v[i][q] = c*x-s*y, s*x+c*y
            if not changed:
                break
        return [int(a[i][i]*S) for i in range(N)], [[int(x*S) for x in row] for row in v]


def spectrum(k):
    h = [[int(x*S) for x in row] for row in block(k)]
    assert all(F(x,S) == y for row, raw in zip(h,block(k)) for x,y in zip(row,raw))
    e, v = propose(h)
    for i in range(N):
        assert abs(sum(row[i]**2 for row in v)-S**2)*10**30 <= S**2
        residual = sum(((d-e[i])*v[t][i]+l*v[t-1][i]+r*v[(t+1)%N][i])**2
                       for t, (d,l,r) in enumerate(h))
        assert residual*10**60 <= S**4
        assert all(abs(e[i]-e[j])*10**8 >= S for j in range(i))
    W = [[sum(v[t][i]*v[(t+12)%N][j] for t in range(N)) for j in range(N)] for i in range(N)]
    return e, v, W


def cos_fixed(x):
    """Approximate cos(x/S), using integers, with output in units of 1/S."""
    den = S*2**24
    assert abs(x) <= den
    val = S
    for j in range(15, 0, -1):
        val = S - (val*x*x)//(den*den*2*j*(2*j-1))
    for _ in range(24):
        val = min(S, max(-S, (2*val*val)//S-S))
    return val


def mixed(spec):
    # For arbitrary one-particle input, the parity after tracing the
    # I/16 switches is a 12-by-12 Hermitian operator. Combine equal
    # frequencies across complementary starts BEFORE taking abs.
    rows, diag = [], []
    for a in range(12):
        row = 0
        for b in range(12):
            flip = PREFIX[a]^PREFIX[b]
            if flip not in (0, 15):
                continue
            bb = b + (12 if flip else 0)
            constant = variation = 0
            for _, v, W in spec:
                for i in range(N):
                    for j in range(N):
                        c = (v[a][i]*v[bb][j]+v[a+12][i]*v[(bb+12)%N][j])*W[i][j]
                        if i == j:
                            constant += c
                        else:
                            variation += abs(c)
            entry = F(abs(constant)+variation, 16*S**4) + F(1,10**12)
            if a == b:
                diag.append(entry)
            row += entry
        rows.append(row)
    assert max(diag) < F(13,10**6) and max(rows) < F(54,10000)
    return max(diag), max(rows)


def response(spec, site, m, t):
    code = m ^ PREFIX[site]
    k, index = (code,site) if code<8 else (code^15,site+12)
    e, v, W = spec[k]
    value = constant = 0
    for i in range(N):
        for j in range(N):
            c = v[index][i]*v[index][j]*W[i][j]
            value += c*cos_fixed((e[i]-e[j])*t)
            if i == j:
                constant += c
    return F(value, S**5), F(constant, S**4)


def exact_start(gamma, site, order=16, cut=False, lapse=P):
    derivative = [F(0)]*(order+1)
    for m in range(16):
        mat = block(m,gamma,cut,lapse)
        w = [[int(i==site) for i in range(N)]]
        for _ in range(order):
            a = w[-1]
            w.append([d*a[i]+u*a[i-1]+v*a[(i+1)%N] for i,(d,u,v) in enumerate(mat)])
        for k in range(0,order+1,2):
            derivative[k] += sum((-1)**(k//2+j)*comb(k,j)*
                                 sum(a*b for a,b in zip(w[j],w[k-j][12:]+w[k-j][:12]))
                                 for j in range(k+1))
    return [x/16 for x in derivative]


def main():
    if not __debug__:
        raise RuntimeError("Checks require normal Python, without -O")
    assert 4**24*(F(1,factorial(32))+F(40,S)) < F(1,10**19)
    spec = [spectrum(k) for k in range(8)]
    print("192 eigenpairs checked with exact integer residuals.")
    diag, rows = mixed(spec)
    print("All-time bounds on |parity|, site mixtures %.10f and arbitrary matter %.10f"
          % (float(diag),float(rows)))
    eps = F(1,10**12)
    for t in (0, MARK):
        out = [response(spec,SITE,m,t) for m in range(16)]
        if not t:
            assert all(abs(x)<eps for x,_ in out)
            continue
        print("m    expectation         infinite-time mean")
        for m,(x,y) in enumerate(out):
            print(f"{m:2}  {float(x): .10f}       {float(y): .10f}")
        for m,sign in ((6,1),(9,-1)):
            x,y = out[m]
            assert sign*x-eps > F(795,1000)
            assert sign*y-eps > F(41,100)
        avg = sum(x for x,_ in out)/16
        assert abs(avg)+eps < diag
        print("I/16 at t=587500:",float(avg))
        for sign in (1,-1):
            # Triple X sign at switches 0,2,3, switch 1 independent.
            group = [m for m in range(16) if (-1)**((13&m).bit_count()) == sign]
            assert len(group) == 8
            for pair in range(16):
                if pair.bit_count() <= 2:
                    for value in range(16):
                        if value & ~pair == 0:
                            assert sum((m & pair)==value for m in group) == 8 >> pair.bit_count()
            x,y = (sum(out[m][j] for m in group)/8 for j in range(2))
            assert -sign*x-eps > F(82,1000) and -sign*y-eps > F(42,1000)
            print(f"X0 X2 X3 = {sign:+d}: {float(x): .10f}       {float(y): .10f}")
    for site in (0,4,7):
        a = exact_start(F(1,4),site)
        assert all(x == 0 for x in a[:16]) and a[16] != 0
        print(f"site {site} at Gamma=1/4, derivatives 0..15 vanish, derivative 16 is {a[16]}")
    a = exact_start(GEN,SITE)
    assert not any(a[:16]) and a[16] == F(743013,2**60)
    print("At the cold-example coupling, site 4 has derivative 16 =",a[16])
    # Each derivative through order 16 is a polynomial in p of degree at
    # most 16. These 17 evaluations prove the identity for every p.
    for i in range(17):
        p = F(i,64)
        jet = exact_start(GEN,SITE,lapse=p)
        assert not any(jet[:16]) and jet[16] == F(743013,2**48)*p**6
    print("17 rational checks certify derivative 16 = 743013 p^6 / 2^48 at site 4.")
    assert not any(exact_start(F(0),0))
    assert not any(exact_start(F(1,4),4,cut=True))
    print("Zero switching and cut-link derivative controls passed.")


if __name__ == "__main__":
    main()
