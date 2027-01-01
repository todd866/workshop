"""Exact checks for a line with one movable boundary. Standard Python 3.11+."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb


def energy(m):
    return F(comb(2*m, m), 4**m)


def right(n, x, cap):
    """Count right exits using at most cap throws at each interior site.

    Each site owns a whole cap-bit tape. Unused suffixes count too.
    Work from n downwards. The index into ways counts downcrossings.
    """
    ways = {0: 1}
    for i in range(n-1, 0, -1):
        new = {}
        for above, tail in ways.items():
            up = above + int(i >= x)
            for down in range(cap-up+1 if up else 1):
                prefixes = comb(up+down-1, down) if up else 1
                new[down] = new.get(down, 0) + tail*prefixes * (1 << (cap-up-down))
        ways = new
    return F(ways.get(0, 0), 1 << ((n-1)*cap))


def success(n, x, cap):
    if x == n-x:
        return 2*right(n, x, cap)
    return right(n, x, cap) + right(n, n-x, cap)


def median(n):
    lo, hi = 0, 2*n+1
    while hi-lo > 1:
        mid = (lo+hi)//2
        if 2*success(n, n//2, mid) >= 1:
            hi = mid
        else:
            lo = mid
    before, at = (success(n, n//2, k) for k in [lo, hi])
    assert 2*before < 1 <= 2*at and 4*hi >= n
    return hi, before, at


def direct(n, x, k):
    # Independent state-space check. Stop when the next tape is exhausted.
    @cache
    def visit(i, counts):
        if i in (0, n):
            return F(i == n)
        if counts[i-1] == k:
            return F(0)
        c = list(counts)
        c[i-1] += 1
        return (visit(i-1, tuple(c)) + visit(i+1, tuple(c)))/2
    return visit(x, (0,)*(n-1))


def shift(v, k):
    k %= len(v)
    return v[-k:]+v[:-k]


def mixer(x, y, a, b, inverse=False):
    # Orthogonal mixer on arbitrary inputs. The forward arm shifts
    # are 0 and b-a. A return passes through the inverse shifts.
    u = [r+s for r,s in zip(x,y,strict=True)]
    v = shift([r-s for r,s in zip(x,y,strict=True)], (a-b if inverse else b-a))
    return ([F(r+s,2) for r,s in zip(u,v,strict=True)],
            [F(r-s,2) for r,s in zip(u,v,strict=True)])


def norm(v):
    return sum(u*u for u in v)


def wave_checks():
    for a,b in product(range(2), repeat=2):
        x, y = [1,2,-3,4], [-3,7,1,0]
        r,s = mixer(x,y,a,b)
        assert mixer(r,s,a,b,True) == (x,y)
        assert norm(r)+norm(s) == norm(x)+norm(y)
    for seq in product(range(2), repeat=7):
        x = [1]+[0]*7
        for m,bit in enumerate(seq):
            x,y = mixer(x, [0]*8, bit, 1-bit)
            assert norm(x) == energy(m+1)
            assert norm(y) == energy(m)/(2*m+2)
            assert mixer(x, [0]*8,bit,bit) == (x,[0]*8)
    # The finite device can alias after it runs out of bins.
    x = [1,0]
    for _ in range(2):
        x,_ = mixer(x,[0,0],0,1)
    assert norm(x) == F(1,2) > energy(2)
    # Refocus the equal pair to bin zero after every 01 mismatch.
    # Represent the unnormalised amplitudes in units of (sqrt(2))^-m.
    x = [1]+[0]*7
    for m in range(10):
        r, s = mixer(x,[0]*8,0,1)
        assert norm(r) == norm(s) == F(1,2)
        assert r[0] == r[1] and not any(r[2:])
        x = [r[0]+r[1], r[0]-r[1]] + r[2:]
        assert norm(x) / 2**(m+1) == F(1,2**(m+1))
    for m in range(256):
        e = energy(m)
        assert 1 <= (4*m+1)*e**2 and (m+1)*e**2 <= 1
        assert (2*m+2)*energy(m+1) == (2*m+1)*e
    # Binary path tag encoded in a fresh bit. Each output arm has norm² 1/2.
    v = [F(1)]
    for m in range(1,11):
        v = [s/2 for s in v]*2
        assert norm(v) == F(1,2**m)


def paths(bits, opens):
    # Two travelling directions per cell. Broken contacts reflect.
    n = len(bits)
    def step(i, sign):
        j = i+sign
        if 0 <= j < n and opens[min(i,j)] and bits[i] == bits[j]:
            return j,sign
        return i,-sign
    states = set(product(range(n),[-1,1]))
    assert {step(*s) for s in states} == states
    pt = (0,1)
    orbit = set()
    while pt not in orbit:
        orbit.add(pt)
        pt = step(*pt)
    assert pt == (0,1)
    assert (orbit == states) == (all(opens) and len(set(bits)) == 1)


def global_control():
    # A single pooled budget counts walk steps, unlike the per-contact budget.
    c = [0]*9
    c[4] = 1
    for k in range(1,13):
        c = [0]+[c[i-1]+c[i+1] for i in range(1,8)]+[0]
        if k in (10,11,12):
            print("pooled control", k, "absorbed", 2**k-sum(c), "of", 2**k)
        assert (2*sum(c) <= 2**k) == (k >= 12)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions (omit -O)")
    wave_checks()
    global_control()
    checks = routes = 0
    for n in range(2,8):
        for x,k in product(range(1,n),range(5)):
            assert direct(n,x,k) == right(n,x,k)
            checks += 1
        for row in product(range(2), repeat=2*n-1):
            paths(row[:n], row[n:])
            routes += 1
    print(checks, "direct right-exit checks and", routes, "routing tables")
    print("sites cap previous success coherent_budget tag_budget")
    for n in [4,8,16,32,64]:
        k,p,q = median(n)
        print(n,k, f"{float(p):.7f}", f"{float(q):.7f}", f"{float(1/energy(k)):.6f}", 2**k)
    assert k == 50 and F(12564512,10**6) < 1/energy(k) < F(12564514,10**6)
    n = 64
    for b in (8, 16):
        cap = next(m for m in range(b*b+1) if b*energy(m+1) < 1)
        tag = b.bit_length()-1
        good, bad = (success(n,n//2,k) for k in (cap,tag))
        print("budget", b, "caps", cap, tag, "success",float(good),float(bad))
        if b == 16:
            assert (cap,tag) == (81,4)
            assert F(78054,100000) < good < F(78055,100000)
            assert F(5445,10**8) < bad < F(5446,10**8)
            for chance in [good,bad]:
                adaptive = 2*(1-F(1,3)+chance)+(1-F(1,3))
                assert (adaptive > 3) == (chance == good)


if __name__ == "__main__":
    main()
