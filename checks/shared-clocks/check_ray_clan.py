"""Finite arithmetic checks and a small stochastic control for CLOCK_RAY_CLAN.md."""
from cmath import exp
from fractions import Fraction as F
from math import comb, cos, log, pi
from random import Random

lam, floor, local = F(27, 100), F(3, 16), F(39, 128)
amax = (1-lam)*local + lam*floor
amin = amax - (1-lam)/2048
cmin, cmax = (x-F(109, 20000) for x in (amin, amax))
assert F(799, 800)**80 > F(9, 10)
assert amax/cmin < F(103, 100)
assert amax/(cmin+lam*F(9, 10)*F(1, 2)*F(4, 5)/8) < F(49, 50)
assert (cmax+lam/80)/amin < F(497, 500)
assert (F(497, 500)**390 < F(1, 10)) and 390*250 <= 99999
assert amin/(amin+cmax+lam/8) > F(45, 100)
pi_upper = F(22, 7)
assert (2*pi_upper/512)**2/6 < F(2, 65536)
assert (4*pi_upper/(3*2048))**2/6+(2*pi_upper/512)**2/12 < F(1, 65536)
lower = (1-F(5*50*4*14, 65536))*F(2, 105)
assert lower > F(1, 67) and F(45, 100)*lower > F(1, 150)
print("one founder lower bound", lower, float(lower))
print("information per block in bits >=", float(F(16, 25))/log(2))

# Exact ordered-pair sums for 4 phase choices in each of three blocks.
def audit():
    rng = Random(65536)
    for k in range(2, 21):
        rows = [tuple(rng.randrange(4) for _ in range(3)) for _ in range(k)]

        def dot(x, y):
            return F(sum((1, 0, -1, 0)[a-b] for a, b in zip(x, y)), 3)

        def total(xs):
            return sum(dot(x, y) for x in xs for y in xs)-len(xs)

        base = total(rows)
        h = [(sum(dot(x, y) for y in rows)-1)/(k-1) for x in rows]
        assert sum(h)*(k-1) == base
        for i, x in enumerate(rows):
            old = rows[:i]+rows[i+1:]
            assert total(old) == base-2*(k-1)*h[i]
            # One exact child, one shifted by +/- a quarter turn.
            # Here rho=1/2 and sigma=0, so the changes average to zero.
            assert sum(total(old+[x, tuple((a+j)%4 for a in x)])
                       for j in (1, -1)) == 2*base
    coeff = {0: F(1)}
    for degree in range(40):
        # Multiply the Fourier polynomial by cos at each step.
        j = degree//2
        assert coeff.get(0, 0) == (F(comb(2*j, j), 4**j) if degree%2 == 0 else 0)
        coeff = {k: (coeff.get(k-1, 0)+coeff.get(k+1, 0))/2
                 for k in range(-degree-1, degree+2, 2)}

audit()

def race(rng, n, m, q, copying, noise=True):
    # Lower endpoint for C and upper for A. Simulate effective propensities.
    a, c, beta = float(amax), float(cmin), .27*cos(.05)**80/8
    def angle():
        return [exp(2j*pi*rng.random()) for _ in range(m)]
    rows = [angle()]
    sums = rows[0].copy()
    good = True
    while rows:
        k = len(rows)
        H = (sum(abs(z)**2 for z in sums)/m-k)/(k*(k-1)) if k > 1 else 1.
        good = good and H >= .8
        if k == n:
            return 1, int(good)
        b = beta*(q+(1-q)*(k-1)/(n-1)) if k > 1 else 0.
        i = rng.randrange(k)
        if rng.random()*(a+c+b*H) >= c+b*H:
            gone = rows[i]
            rows[i] = rows[-1]
            rows.pop()
            sums = [s-z for s, z in zip(sums, gone)]
            continue
        while k > 1:
            h = (sum((s*z.conjugate()).real for s, z in zip(sums, rows[i]))/m-1)/(k-1)
            if rng.random()*(c+b) < c+b*h:
                break
            i = rng.randrange(k)
        old = rows[i]
        if not copying:
            x, y = angle(), angle()
        elif noise:
            x = [z*exp(1j*rng.uniform(-1, 1)*4*pi/(3*2048)) for z in old]
            y = [z*exp(1j*rng.uniform(-1, 1)*2*pi/512) for z in x]
        else:
            x = y = old
        rows[i] = x
        rows.append(y)
        sums = [s-z+u+v for s, z, u, v in zip(sums, old, x, y)]
    return 0, 0

def exact(n, q):
    # Zero transmission error. All carriers are then aligned.
    product = denominator = F(1)
    t = F.from_float(cos(.05)**80)
    for k in range(1, n):
        Q = q+(1-q)*F(k-1, n-1) if k > 1 else F(0)
        product *= amax/(cmin+lam*t*Q/8)
        denominator += product
    return float(1/denominator)

if __name__ == "__main__":
    n, m, runs = 64, 4, 4000
    for idx, (q, copy, noise) in enumerate(((.5, True, True), (0, True, True),
                                           (.5, False, True), (.5, True, False))):
        rng = Random(2048+idx)
        data = [race(rng, n, m, q, copy, noise) for _ in range(runs)]
        wins, coherent = map(sum, zip(*data))
        print(n, m, runs, q, copy, noise, wins, coherent)
        if not noise:
            p = exact(n, F(q))
            print("zero error fixation probability", p)
            assert wins == coherent and abs(wins-runs*p) < 6*(runs*p*(1-p))**.5
