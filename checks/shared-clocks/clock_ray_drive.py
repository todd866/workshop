"""Exact audits for CLOCK_RAY_DRIVE.md. Python 3.10+, no packages."""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import gcd


@cache
def block(n, p, m, k):
    # Size m, k low loads. Compute mean torque and useful power separately.
    ds = [Q(p, n)-1]*k + [Q(p, n)]*(m-k)
    drive = sum(2*(1+d/4) for d in ds)
    drag = sum(2+d for d in ds)
    v = drive/drag
    work = sum((1+d)*v*v for d in ds)
    z = Q(p, n)-Q(k, m)
    loss = m*(3+z)*z*z/(4*(2+z)**2)
    assert loss == m + sum(ds)/2 - work
    assert m*z*z/9 <= loss <= m*z*z/2
    if gcd(p, n) == 1 and m < n:
        assert loss >= Q(1, 9*n*n*m)
    return loss


def check_partitions(n, p):
    # Cheapest loss at each number of components, over every ordering.
    # Extend an ordered partition by its first block. No balance formula
    # is used to prune the candidates.
    @cache
    def solve(size, lows, count):
        if count == 1:
            return block(n, p, size, lows)
        return min(block(n, p, m, k)+solve(size-m, lows-k, count-1)
                   for m in range(1, size-count+2)
                   for k in range(max(0, m-size+lows), min(m, lows)+1))
    c, r = min((solve(n, p, r)/(r-1), r) for r in range(2, n+1))
    if gcd(p, n) > 1:
        assert c == 0
    else:
        assert c >= Q(4, 9*n**3)
    if n >= 11 and n % 2 and p == 2:
        assert r == 2
        assert c == sum(block(n, 2, m, 1) for m in (n//2, n//2+1))
        print("n", n, "break-even", c, "scaled", round(float(c*n**3), 7))
    return c


def wards(n, low, mask):
    start = 0
    for i in range(n):
        if not mask & (1 << i):
            yield i+1-start, sum(j in low for j in range(start, i+1))
            start = i+1


def local(n, p):
    fee = Q(1, 9*n**3)
    checked = 0
    full = (1 << (n-1))-1
    for low in combinations(range(n), p):
        def net(mask):
            return n - fee*mask.bit_count() - sum(
                block(n, p, m, k) for m, k in wards(n, low, mask))
        for mask in range(full+1):
            old = net(mask)
            blocks = list(wards(n, low, mask))
            at = 0
            better = 0
            for (m, l), (k, j) in zip(blocks, blocks[1:]):
                at += m
                gain = net(mask | (1 << (at-1))) - old
                if l*k == j*m:
                    assert gain == -fee
                else:
                    assert gain+fee >= Q(4, 27*n**3)
                    better += 1
            assert (better == 0) == (mask == full)
            checked += 1
    return checked


def example():
    n, p, fee = 5, 2, Q(1, 1125)
    checks = 0
    for low in combinations(range(n), p):
        ds = [Q(p,n)-(i in low) for i in range(n)]
        # Arbitrary phases. Squared private frequencies 2,3,5,7,11.
        private = []
        for d, w2 in zip(ds, (2, 3, 5, 7, 11)):
            a, h = Q(1, 2), 2+d
            x, y = 2*a*h/(h*h+w2), 2*a/(h*h+w2)
            assert h*x+w2*y == 2*a and h*y == x
            private.append((1+d)*(x*x+w2*y*y)/2)
        target = n + sum(private) - fee*(n-1)
        for links in range(1 << (n-1)):
            loss = sum(block(n, p, m, k) for m, k in wards(n, low, links))
            common = n - loss - fee*links.bit_count()
            for free in range(1 << n):
                work = common + sum(q for i, q in enumerate(private) if free & (1 << i))
                assert work <= target
                assert (work == target) == (links == 15 and free == 31)
                checks += 1
        if low == (0, 1):
            uncoupled = n - sum(block(n, p, 1, int(i in low)) for i in range(n))
            for label, net in (("independent", uncoupled+sum(private)),
                               ("rigid", n-4*fee), ("shared", target)):
                print(label, net, round(float(net), 8))
    print("five-site designs with placements", checks)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    ds = [(n, p) for n in range(2, 14) for p in range(1, n)]
    ds += [(n, 2) for n in (15, 17, 21, 31, 41)]
    for n, p in ds:
        check_partitions(n, p)
    print("partition problems", len(ds))
    example()
    print('orders and link patterns', sum(local(n, p) for n, p in ((5, 2), (7, 3), (9, 4))))


if __name__ == "__main__":
    main()
