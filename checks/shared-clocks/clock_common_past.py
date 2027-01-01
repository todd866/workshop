"""Independent checks of the full-ball memory window. Standard library only."""
from math import exp, log, log1p, expm1
from fractions import Fraction as Q


def cost(x):
    return x+x*x/2+x*x*x/3


def hazard(x):
    return x-cost(-expm1(-x))


def direct(b, radius, width):
    # Invert the radial coordinate, y = 1/(b+r). For r < width,
    # integrate (r-R)^3/(b+r)^4 in log(b+r) by Simpson's rule.
    # For r >= width integrate the shell between the two spherical
    # boundaries. The transformed difference of two cubes divided by y
    # is quadratic, so three rational samples integrate it exactly.
    if width <= radius:
        return 0., Q(0)
    a, c = b+radius, b+width
    n = 1024
    length = log(c/a)
    h = length/n

    def young(i):
        r = float(a)*exp(i*h)-float(b)
        return ((r-float(radius))/(r+float(b)))**3

    first = h/3*(young(0)+young(n)+sum((4 if i%2 else 2)*young(i) for i in range(1, n)))
    if width <= 2*radius:
        return first, Q(0)

    def shell(y):
        if y == 0:
            return 3*(width-2*radius)
        r = 1/y-b
        return ((r-radius)**3 - (r-width+radius)**3)*y*y

    end = 1/c
    extra = end/6*(shell(Q(0))+4*shell(end/2)+shell(end))
    return first, extra


def run():
    worst = 0.
    count = 0
    for b in map(Q, ("1/3", "1", "7")):
        for radius in map(Q, ("0", "1/8", "1", "5", "13")):
            for width in (radius/2, radius, radius+Q(1, 10), 3*radius/2,
                          2*radius, 2*radius+Q(1, 13), 3*radius+2, Q(29)):
                count += 1
                first, extra = direct(b, radius, width)
                z = max(Q(0), (width-radius)/(b+width))
                d = radius/(b+width)
                assert extra == cost(z)-cost(min(d, z))
                u = max(0., log((b+width)/(b+radius)))
                mass = u-float(cost(min(z, d)))
                err = abs(mass-(first+float(extra)))
                worst = max(worst, err)
                assert err < 1e-9
                assert -1e-13 <= hazard(u)+1e-13 <= mass+2e-13 <= u+3e-13
                assert (mass > 0) == (width > radius)
    print(count, "finite windows, exact rational old shell integral in each")
    print("Maximum numerical error including young interval: %.3g" % worst)
    print("kappa   median excess   median age at HL=9   mean conformal distance")
    for k in (0.01, 0.1, 1., 2., 10.):
        lo, hi = log(2)/k, log(2)/k+11/6
        assert hazard(lo)*k <= log(2) and hazard(hi)*k >= log(2)-1e-12
        for _ in range(60):
            mid = (lo+hi)/2
            if hazard(mid)*k < log(2):
                lo = mid
            else:
                hi = mid
        print(f"{k:5g}    {mid:11.6f}      {mid+log1p(9):11.6f}            "
              + ("finite" if k > 1 else "infinite"))
    print("HL    probability of a shared arrival within HT=3, kappa=1")
    for size in (0, 1, 9, 18, 20):
        u = max(0., 3-log1p(size))
        print(f"{size:2d}    {-expm1(-u+cost(min(size*exp(-3), -expm1(-u)))):.9f}")


if __name__ == "__main__":
    run()
