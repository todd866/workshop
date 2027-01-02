"""Numerical controls for the two positive spectral components. Standard library."""
from math import cos, sin, sqrt, pi, exp, fsum
from cmath import sqrt as csqrt


def check(a, q, steps=16, modes=128):
    assert a*sqrt(q) >= 64
    # Log-rate quadrature. Integrate the half-Cauchy mixing variable analytically.
    nodes = []
    for j in range(-55*steps, 64*steps):
        s = exp((j+.5)/steps)
        weight = 2/pi*(1/csqrt(1-1j*q*s)).imag/steps
        nodes.append((s, weight, exp(-a*s)))
    assert abs(fsum(w for s,w,e in nodes)-1) < 1e-12
    p = fsum(w*(1-e*(1+a*s+(a*s)**2/2)) for s,w,e in nodes)
    assert 0 < p < 3/(a*sqrt(q))
    odd = []
    first = []
    for k in range(1, modes+1):
        b = 1/sqrt(1+q*k)
        full = fsum(w*s*s/(s*s+k*k) for s,w,e in nodes)
        assert abs(full-b) < 1e-13
        # Tail of the gamma integral of squared sinc, from a to infinity.
        tail = fsum(w*e*s*s/(s*s+k*k) *
                    (1+(s/k)**2*(1-cos(k*a))+(s/k)*sin(k*a))
                    for s,w,e in nodes)
        u = full-tail
        assert 0 < u < b and u <= p
        first.append(u)
        odd.append(sqrt(b*b-u*u))
    assert p+2*sum(odd) < 1
    # Recover the complex coefficients from a sampled truncated density.
    n = 4*modes
    angles = [2*pi*j/n for j in range(n)]
    weights = [(1-p+2*fsum(v*sin(k*t) for k,v in enumerate(odd,1)))/n
               for t in angles]
    assert min(weights) > 0 and abs(sum(weights)+p-1) < 1e-12
    err = 0
    for k,u in enumerate(first, 1):
        z = sum(w*complex(cos(k*t), sin(k*t)) for t,w in zip(angles,weights))
        target = 1/(1+q*k)
        for value in (abs(u+z)**2, u*u+abs(z)**2):
            err = max(err, abs(value/target-1))
    assert err < 1e-9
    print(a, q, "arc mass", p, "initial loss", 2*p*(1-p), "max rel error", err)


if __name__ == "__main__":
    for a in (1., .5, .25, .125):
        check(a, (64/a)**2)
