"""Checks for CLOCK_ODDS.md. Run with Python 3 and NumPy."""
from fractions import Fraction as F
from math import exp, log1p, pi
import numpy as np


def geometry():
    count = 0
    for j in range(1, 61):
        s = F(j, 60)
        for i in range(1, 401):
            budget = F(i, 5)
            factor = s * budget
            if factor <= 1:
                continue
            travel = (factor-1)/(2*budget)  # fraction of remaining radius
            inside = travel + s < 1
            assert inside == ((3*s-2)*budget < 1)
            assert inside or s > F(2, 3)
            count += 1
        if s > F(2, 3):
            budget = 2/(3*s-2)
            assert s*budget > 1
            assert (s*budget - 1)/(2*budget) + s > 1
    return count


def neg_band(m, d):
    # Average the proposed sign law over a uniform band [m-d, m+d].
    return (log1p(exp(-2*pi*(m-d))) - log1p(exp(-2*pi*(m+d)))) / (4*pi*d)


def sign_kernel(m, d, shift):
    # Direct quadratic form of the compressed Fourier projection in log area.
    # No logistic functions or Gamma factors in this calculation.
    t = np.arange(1, 8001) / 100
    integrand = (np.sin(m*t) * np.sinc(d*t/pi) * np.cos(shift*t)
                 / np.sinh(t/2))
    integral = (m + integrand[:-1].sum() + integrand[-1]/2)/100
    return 0.5 - integral/(2*pi)


def check_packets():
    max_gap = 0.
    trials = 0
    for m in (.1, .25, .5, 1., 2.):
        for d in (.05*m, .2*m, .9*m):
            for gamma in (0.5, 1., 1.5, 2.):
                centre, width = m/gamma, d/gamma
                base = neg_band(centre, width)
                assert base >= 1/(1+exp(2*pi*centre)) - 1e-14
                for shift in (0., .125, .5, 2.):
                    target = (neg_band(centre+shift, width)
                              + neg_band(centre-shift, width))/2
                    actual = sign_kernel(centre, width, shift)
                    assert actual >= base - 1e-13
                    max_gap = max(max_gap, abs(actual-target))
                    trials += 1
    assert max_gap < 1e-13
    print(f"Sign kernel against integrated band law: {trials} cases, gap < 1e-13")
    for label, gamma, shift in (("area", 1., 0.), ("volume", 1.5, 0.),
                                ("area with +/-0.5 shifts", 1., .5)):
        p = sign_kernel(.5/gamma, .1/gamma, shift)
        print(f"k uniform on [0.4,0.6], {label}: negative sign {p:.8f}")


def check_full_spectrum():
    # psi(A) = sqrt(2) exp(-A) A^(-im). In Fourier space z = tan(theta).
    # Compare the actual negative half of its intensity with Mellin averaging.
    k = np.arange(-20000, 20001) / 1000
    theta = (np.arange(80000) + 0.5)*pi/80000 - pi/2
    for m in (-1., -.5, 0., .5, 1.):
        weights = np.exp(2*m*theta)
        direct = weights[theta < 0].sum()/weights.sum()
        mellin = (1/np.cosh(pi*(k-m))/(1+np.exp(2*pi*k))).sum()/1000
        assert abs(direct - mellin) < 1e-13
        assert abs(direct - 1/(1+exp(pi*m))) < 1e-13
    print("Mixed-branch packets: 5 direct intensity checks, gap < 1e-13")


if __name__ == "__main__":
    print(f"Strictly future crossings, rational checks: {geometry()}")
    check_packets()
    check_full_spectrum()
