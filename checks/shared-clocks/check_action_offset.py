"""Independent analytic examples and finite spectral checks."""
from math import pi, cos, sin, fsum
from random import Random


def contrast(t, gap):
    # Equal weights at zero and in a uniform band [gap,gap+2pi].
    if t == 0:
        return .5
    return .5*cos((gap+pi)*t)*sin(pi*t)/(pi*t)


def shifted(n, a, f):
    return fsum((n-abs(k))*f(abs(k+a))/n for k in range(1-n, n))


def test(seed):
    rng = Random(seed)
    A = pi*rng.uniform(1, 3.9)
    a = rng.random()/2
    L = rng.uniform(.01, 1)
    z = [A*rng.random() for _ in range(7)]
    gaps = [x-y for x in z for y in z]
    B = max(pi, A-2*pi)
    C = max(8*L*L*pi*pi, 2*pi*pi/(1-B/(2*pi))**2)

    def f(t):
        return fsum((1-cos(L*x))*cos(t*x) for x in gaps)/len(gaps)

    for n in (2, 3, 16, 31, 100):
        b = shifted(n, 0, f)
        T = shifted(n, a, f)
        direct = fsum((1-cos(L*x))*cos(a*x)*(sin(n*x/2)/sin(x/2))**2
                      for x in gaps if x != 0)/len(gaps)/n
        assert abs(direct-T) < 1e-11
        assert (T-cos(2*pi*a)*b)**2 <= b*C/n+1e-10


if __name__ == "__main__":
    for i in range(100):
        test(i)
    for k in range(1, 257):
        for g in (1e-5, pi/8, pi):
            assert abs(contrast(k, g)) < 1e-13
        for a in (-.25, .25):
            assert abs(contrast(k+a, pi)) < 1e-13
    assert abs(contrast(.25, pi)) < 1e-13
    assert abs(contrast(.5, pi)+1/pi) < 1e-13
    for a in (1/6, 1/4, 1/3, 1/2):
        y = shifted(1024, a, lambda t: contrast(t, pi))
        print(a, y, .5*cos(2*pi*a))
        assert abs(y-.5*cos(2*pi*a)) < .001
    print("500 finite tests, 768 whole ticks and 513 quarter offsets")
