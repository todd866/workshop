"""Finite selection and transport checks for SHEAR_BID.md. Standard library."""
from cmath import exp as phase_exp
from math import cos, exp, ceil, pi, sin, e, fsum, isclose

TAU = 2*pi
GAMMA = 0.5
BETA = 0.018
U = GAMMA/(2*e)
COST = BETA/(8*U**2)
GRID = 5
ERRORS = (-.25, -.125, .125, .25)
MU = fsum(sin(TAU*x)**2 for x in ERRORS)/len(ERRORS)
assert .25 <= COST <= .3


def stroke(L, delta, modes, steps):
    """Moving-frame Fourier ODE plus dissipation, with independent energy check."""
    count = ceil(steps*L)
    dt = L/count
    visc = [delta*(TAU*j)**2 for j in range(modes+1)]

    def rhs(v, t):
        rot = phase_exp(1j*TAU*t)
        rev = rot.conjugate()
        y = [v[1].conjugate()] + v + [0j]
        drag = [(v[j]+GAMMA/2*(rot*y[j]+rev*y[j+2]))/L for j in range(modes+1)]
        dy = [-visc[j]*a-b for j, (a, b) in enumerate(zip(v, drag))]
        heat = 4*sum(visc[j]*abs(v[j])**2 for j in range(1, modes+1))
        work = 4*sum((a.conjugate()*b).real for a, b in zip(v, drag))-2*v[0].real*drag[0].real
        return dy, heat, work

    def move(v, slope, step):
        return [a+b*step for a, b in zip(v, slope)]

    v = [1+0j]+[0j]*modes
    loss = work = 0.0
    for i in range(count):
        t = i*dt
        a, h1, w1 = rhs(v, t)
        b, h2, w2 = rhs(move(v, a, dt/2), t+dt/2)
        c, h3, w3 = rhs(move(v, b, dt/2), t+dt/2)
        d, h4, w4 = rhs(move(v, c, dt), t+dt)
        v = [x+dt*(p+2*q+2*r+s)/6 for x, p, q, r, s in zip(v, a, b, c, d)]
        loss += dt*(h1+2*h2+2*h3+h4)/6
        work += dt*(w1+2*w2+2*w3+w4)/6
    energy = abs(v[0])**2+2*sum(abs(z)**2 for z in v[1:])
    m = (v[1]*phase_exp(-1j*TAU*L)).real
    assert abs(work+energy+loss-1) < 2e-7
    return m, 1-energy-loss


def limit(g):
    return fsum(cos(TAU*x-g*sin(TAU*x))-cos(TAU*x) for x in ERRORS)/(len(ERRORS)*MU)


def scores(n, modes=4, steps=32):
    scale = GAMMA**2*MU/(2*pi*pi*e*e*n*n)
    delta = n**-4
    loads = {x: stroke(n+x, delta, modes, steps) for x in ERRORS}
    price = BETA*fsum((m/U)**2 for m, _ in loads.values())/(scale*len(ERRORS))
    result = {}
    for j in range(-4*GRID, 4*GRID+1):
        gain = j/(2*GRID)
        result[j] = fsum(stroke((n+x)*(1+gain*m/U), delta, modes, steps)[1]-w
                         for x, (m, w) in loads.items())/(scale*len(ERRORS))
    return result, price, scale


def fixation(M, j, k, s, W, price):
    # Score every possible number of mutants by explicit partner counts.
    cx, cy = price*(j/GRID)**2, price*(k/GRID)**2
    X, Y, Z = W[2*j], W[2*k], W[j+k]
    sums = [0.]
    for i in range(1, M):
        d = ((i-1)*Y+(M-i)*Z-((M-i-1)*X+i*Z))/(M-1)-(cy-cx)
        if j < k <= 2 and M >= 12:
            assert d >= .02/GRID
        sums.append(sums[-1]+d)
    difference = (M-2)/2*(Y-X)-(M-1)*(cy-cx)
    assert isclose(sums[-1], difference, abs_tol=1e-9, rel_tol=1e-11)
    p = 1/fsum(exp(-s*z) for z in sums)
    assert p <= (1+10*M*s)/M + 1e-12
    return p


def contest(M, s, W, price):
    def potential(j):
        return (M-2)/2*W[2*j]-(M-1)*price*(j/GRID)**2

    sites = range(-2*GRID, 2*GRID+1)
    assert min(potential(2)-potential(i) for i in (1, 6)) >= M/200
    assert all(W[2*i]-price*(i/GRID)**2 > .04 for i in range(1, 7))
    weights = {j: exp(s*potential(j)) for j in sites}
    for j in list(sites)[:-1]:
        a = fixation(M, j, j+1, s, W, price)
        b = fixation(M, j+1, j, s, W, price)
        assert isclose(weights[j]*a, weights[j+1]*b, rel_tol=1e-10)
    return sum(weights[j] for j in range(2, 6))/fsum(weights.values())


def main():
    print("n  gain cost  max work residual  gain at peak  M=120  M=30*n")
    for n in (16, 32, 64, 128):
        W, price, scale = scores(n)
        residual = max(abs(value-limit(j/(2*GRID))) for j, value in W.items())
        assert residual < 1/n and abs(price-COST) < 1/n
        assert W[-2] < 0 < W[2]
        s = 50000*scale
        p, q = (contest(M, s, W, price) for M in (120, 30*n))
        peak = max(range(-10, 11), key=lambda j: 59*W[2*j]-119*price*(j/GRID)**2)
        print(n, *(f"{x:.7f}" for x in (price, residual, peak/GRID, p, q)), flush=True)
        if n == 32:
            other, cost, _ = scores(n, 6, 64)
            refinement = max(abs(cost-price), max(abs(W[j]-other[j]) for j in W))
            print("refinement", refinement, flush=True)
            assert refinement < 1e-4
        assert isclose(contest(12, 0, W, price), 4/21)
        for M in (12, 120):
            # A fixed enablement cost can reverse the very first step.
            gain = (M-2)/(M-1)*W[1]-price/GRID**2
            assert 0 < gain < .12
            assert (M-2)/(M-1)*W[1] - price/GRID**2 - .12 < 0
    print("cost limit", COST)


if __name__ == "__main__":
    main()
