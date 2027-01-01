"""Python 3.10+. Exact scalar tests and finite angular/dynamic checks for RaySpark."""
from cmath import exp
from fractions import Fraction as Q
from math import acos, asin, cos, expm1, log1p, pi, sin, sqrt
from random import Random

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def constants():
    assert Q(199, 200)**80 > Q(1, 2)
    assert Q(3, 8)*Q(1, 32)*(1-Q(1, 65536)) > Q(1, 86)
    assert Q(7, 8)*Q(61, 256)*Q(73, 100) > Q(1, 8)
    assert Q(8, 1)*Q(27, 100)*Q(1, 16)/2 == Q(27, 400)
    assert Q(1, 2)*Q(1, 6)*2*Q(9, 10)**2 == Q(27, 200)
    for lam in (Q(1, 4), Q(27, 100)):
        cost = Q(109, 20000)+Q(1, 2048)
        assert lam*Q(3, 16)*Q(27, 200)-cost > Q(1, 3000)
        assert (1-lam)*Q(7, 8)*Q(17, 256)-lam*Q(1, 8)-cost > Q(1, 3000)
    # Bernoulli in blocks of 1000 generations.
    assert Q(26, 25)**500 * Q(1, 100) * Q(1, 10) / (86*1000) > Q(9, 10)
    assert asin(.1)/pi < .05
    assert Q(27, 800)/16+Q(3, 8*4194304)+Q(1, 1000)-cost+Q(1, 2048) < -Q(1, 500)
    assert Q(497, 500)**1000 < Q(1, 400)


def gate(u):
    return (1+cos(u))/2


def contacts():
    rng = Random(398)
    for _ in range(512):
        d, start = rng.uniform(-pi, pi), rng.uniform(-pi, pi)
        u = [start+j*pi/2 for j in range(4)]
        avg = sum(gate(t)**2*gate(t-d) for t in u)/4
        assert abs(avg-(3/16+cos(d)/8)) < 1e-14
    # Local reuse, followed by pooling. Direct angular integration at each
    # trial orientation checks the complex first moment and second harmonic.
    for k in (1, 2, 3, 12, 128):
        angles = [rng.uniform(-pi, pi) for _ in range(k)]
        z = sum(exp(1j*y) for y in angles)/k
        turns = [i*2*pi/32 for i in range(32)]
        f = [sum(gate(t)**2*gate(t-x+y) for t in turns for y in angles)/(32*k)
             for x in turns]
        assert abs(sum(f)/32-3/16) < 1e-13
        assert abs(sum(exp(1j*x)*v for x, v in zip(turns, f))/32-z/16) < 1e-13
        assert abs(sum(exp(2j*x)*v for x, v in zip(turns, f))/32) < 1e-13
    # Original two squared gates. Test the worst slope for each pair.
    threshold = (sqrt(6)-2)/2
    passed = 0
    for j in range(20000):
        d = pi*(j+.5)/20000
        c = cos(d/2)
        slope = min(2*(4/9)*c+8*(1/36)*cos(d)*z for z in (-1, 1))
        assert (slope >= 0) == (c >= threshold)
        passed += int(slope >= 0)
    assert abs(passed/20000-2*acos(threshold)/pi) < 1/20000
    print("original two-gate sufficient fraction", 2*acos(threshold)/pi)


def sinc(x):
    return sin(x)/x if x else 1.


def compete(resultant, reuse, steps=2200, lam=.26):
    # One representative C class with adverse local and cost endpoints.
    # Retain all harmonics able to reach the first moment by the last step.
    # Each update requires just one more input harmonic than its output.
    F, local = 3/16, 39/128
    A0 = (1-lam)*local+lam*F
    B0 = A0-(1-lam)*7/8*17/256
    C0 = A0-(1-lam)/2048-109/20000
    rho = [sinc(i*4*pi/(3*2048))*(1+sinc(i*2*pi/512))/2 for i in range(steps+2)]
    eta = cos(.1)**40
    b = [1.] + [0.]*(steps+1)
    c = b.copy()
    shares = [.495, .495, .01]
    first = crossover = midway = None
    trough = (shares[2], 0)
    for t in range(steps):
        _, pb, pc = shares
        # c and b are cosine moments about the realized direction.
        xb = lam/16*((1+pb)*b[1]+pc*eta*c[1])/2
        xc = lam/16*((1+pc)*eta**2*c[1]+pb*eta*b[1])/2
        if t == 0:
            xc = lam/16*eta**2*reuse*resultant/2
        B, C = B0+2*xb*b[1], C0+2*xc*c[1]
        values = [p*w for p, w in zip(shares, (A0, B, C))]
        shares = [v/sum(values) for v in values]
        trough = min(trough, (shares[2], t+1))
        if t == 999:
            midway = shares[2]
        if crossover is None and shares[2] >= .99:
            crossover = t+1
        b = [1.]+[(B0*b[j]+xb*(b[j-1]+b[j+1]))/B for j in range(1, len(b)-1)]
        c = [1.]+[rho[j]*(C0*c[j]+xc*(c[j-1]+c[j+1]))/C for j in range(1, len(c)-1)]
        if not t:
            assert reuse*resultant/86 <= c[1] <= 27/400*reuse*resultant
        if first is None and c[1] >= .9:
            first = t+1
    return first, c[1], shares[2], trough, midway, crossover


if __name__ == "__main__":
    constants()
    contacts()
    for r, e in ((0., 1.), (.02, 0.), (.02, .01), (.2, .01), (.2, 1.)):
        tick, m, p, low, interim, cross = compete(r, e)
        print("resultant, reused fraction, first 0.9, last m, last share", r, e, tick, m, p)
        print("min share and step, share at 1000, first 99%", low, interim, cross)
        if r*e:
            assert tick is not None and m > .9 and cross is not None and p > .99
            if r == .02:
                assert 5e-8 < low[0] < 7e-8 and 4e-6 < interim < 6e-6
                assert tick < 1000 < cross and low[1] < tick
                risk = -expm1(1_000_000*log1p(-low[0]))
                print("chance of any C in a million independent draws at trough", risk)
                assert .059 < risk < .061
        else:
            assert tick is None and m == 0 and p < .01
