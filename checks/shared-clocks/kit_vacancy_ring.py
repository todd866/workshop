"""Exact vacancy and neighbour imitation checks. Inputs bounded by kit_vacancy.py."""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("enable assertions")

# Wider than the asserted brackets plus 2*40*1e-14 and 1e-14 respectively.
G = (F(354288, 10**11), F(354291, 10**11))
N = (F(53287811, 10**8), F(53287815, 10**8))
PRICE = F(39, 10**7)


def rates(n, k, x, y):
    c, d, u, v = 1+x, 1-x, 1+y, 1-y
    return {1: (c, 1), 2: (u, d), n-2: (c, v), n-1: (1, d)}.get(k, (u, v))


def direct(n, k, x, y):
    z = [int(i < k) for i in range(n)]
    w = [x*z[i]+(y-x)*(z[i-1]+z[(i+1) % n]) for i in range(n)]
    up = down = F(0)
    for i, current in enumerate(z):
        for j, h in ((i-1, (i+1) % n), ((i+1) % n, i-1)):
            p = (1+w[j]-w[h])/2
            assert 0 < p < 1
            if current != z[j]:
                if current:
                    down += p
                else:
                    up += p
        if current and not z[i-1]:
            assert w[i]-w[i-1] == (2*x-y if k in (1, n-1) else x) < 0
    return up, down


def denom(n, x, y, check=False):
    term = total = F(1)
    for k in range(1, n):
        up, down = rates(n, k, x, y)
        if check:
            assert direct(n, k, x, y) == (up, down)
        term *= F(down)/up
        total += term
    c, d = 1+x, 1-x
    R = ((1-y)/(1+y))**(n-4)
    assert total == 1+1/c+d*(1-R)/(2*y*c)+d*(1+d)*R/c**2
    return total


def main():
    count = 0
    for gain, installs in ((G[0], N[1]), (G[1], N[0])):
        b = gain/3
        a = b-PRICE*installs
        assert -b < a < 0
        x, y = a/2560, (a+b)/2560
        prev = None
        for n in range(7, 28):
            val = denom(n, x, y, check=True)
            count += n-1
            assert val > n if n <= 10 else val < n
            r = (1-y)/(1+y)
            if prev is not None:
                assert val == r*prev+(1-r)*(1+1/(1+x))+(1-x)/((1+y)*(1+x))
            if n in (10, 11):
                print("n", n, "fixation minus neutral", float(1/val-F(1,n)))
            prev = val
        print("a, b, paid fraction", float(a), float(b), float(PRICE*installs/gain))
    print(count, "block checks at both interval endpoints")
    # A price that makes both the singleton and bulk lose.
    assert F(5, 10**6)*N[0] > 2*G[1]/3
    # The same wiring loses to the trained unpaid resident when unretuned.
    # This last comparison is checked on the actual graph in kit_vacancy.py.


if __name__ == "__main__":
    main()
