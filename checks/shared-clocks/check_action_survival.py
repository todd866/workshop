"""Check sampled survival via a finite compound Poisson approximation, d=1."""
from math import pi, exp, expm1, cos, sin, log, fsum


def kernel_check():
    for j in range(1, 501):
        x = 8*pi*j/500
        val = fsum((1-cos(k*x))/k**2 for k in range(1, 401))
        assert val <= pi*x/2


def approximate(dt, steps):
    # Integrate in log s and log angle. The angle is the absolute
    # principal value of a wrapped Cauchy jump of scale dt*s.
    h = 1/steps
    nodes = []
    for j in range(-24*steps, 4*steps):
        s = exp((j+.5)*h)
        r = exp(-dt*s)
        nodes.append((h*exp(-s)*(-expm1(-2*dt*s))/(2*pi),
                      expm1(-dt*s)**2, 4*r))
    jumps = []
    for j in range(-34*steps, 0):
        a = pi*exp((j+.5)*h)
        ss = sin(a/2)**2
        w = h*a*fsum(c/(b+r*ss) for c,b,r in nodes)
        jumps.append((a,w))
    # Before reducing total accumulated angle modulo 2 pi.
    mean = fsum(a*w for a,w in jumps)/dt
    errors = []
    for k in range(1, 9):
        survival = exp(-4*fsum(w*sin(a*k/2)**2 for a,w in jumps))
        errors.append(abs(survival-1/(1+k*dt)))
    return mean, max(errors)


if __name__ == "__main__":
    kernel_check()
    means = []
    for j in (0, 2, 4, 6, 8, 10, 12):
        dt = 2.0**(-j)
        m, err = approximate(dt, 32)
        low = (log(1/dt)-1)/pi
        high = .5+(log(2*pi/dt)+1)/pi
        print(j, m, err)
        assert low < m < high and err < 0.0001
        means.append(m)
    assert abs((means[-1]-means[-2])/2-log(2)/pi) < .001
