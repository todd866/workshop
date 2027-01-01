"""Clock and code compatibility from two-domain fuel contests.

Run beside kit_defer.py with Python 3.10 or later. All checks use integers
or fractions. Only the final display rounds to floating point.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, prod

from kit_defer import draw, fix, order

if not __debug__:
    raise RuntimeError("Enable assertions")

B = range(2)
CODES = tuple(product(B, repeat=2))
TYPES = tuple(product(B, CODES))


def queue(p, r, c):
    return (r-p)*(1-2*c)


@cache
def service(q, sender_long, priority):
    """Count every maximal trace of the four senders and two receivers."""
    cap = (4+sender_long,)*4 + (5-sender_long,)*2
    target = tuple(4+int(sender_long and max(q[i//2]) <= 0) for i in range(4))
    target += tuple(4+int(not sender_long and min(q[0][j], q[1][j]) >= 0)
                    for j in B)

    @cache
    def traces(t):
        x, y = t[:4], t[4:]
        debt = [[q[i//2][j]+x[i]-y[j] for j in B] for i in range(4)]
        assert all(abs(v) <= 1 for row in debt for v in row)
        count = 0
        for k, limit in enumerate(cap):
            if t[k] == limit:
                continue
            if k < 4:
                if max(debt[k]) > 0:
                    continue
                if x[k] == x[k ^ 1] == 0 and k % 2 != priority[k//2]:
                    continue
            elif any(row[k-4] < 0 for row in debt):
                continue
            count += traces(t[:k]+(t[k]+1,)+t[k+1:])
        if count == 0:
            assert t == target, (q, cap, priority, t, target)
            return 1
        return count

    count = traces((0,)*6)
    traces.cache_clear()
    lengths = []
    for i, j in product(range(4), B):
        v = q[i//2][j]
        actual = int(v == 0)+min(target[i]+(v == 1), target[j+4]+(v == -1))
        assert actual == 4+(v == 0)+(v == -1 and target[i] == 5)+(v == 1 and target[j+4] == 5)
        assert actual in (4, 5)
        lengths.append(actual)
    return count, tuple(lengths)


def table(code):
    u, b = code
    return tuple((1 if b else 2) if i == u else 0 for i in B)


def indexed(reader, writer):
    """Use the previous contest's actual wait tables and six-cell banks."""
    u, b = reader
    total = set()
    for l, m, offset in product((4, 5), (4, 5), range(3)):
        receipts = 0
        for x, y, coin in product(B, repeat=3):
            first = order(*table(writer), x, y, coin)
            assert first in B
            for k, (z, length) in enumerate(((x, l), (y, m))):
                guess = (b ^ (first == u)) if k == u else 0
                payout = draw(z, guess, length, offset)
                assert payout == 64*(guess == z)
                receipts += payout
        total.add(Q(receipts, 8))
    assert len(total) == 1
    return total.pop()


def dot(u, v):
    return 0 if u[0] != v[0] else (1 if u == v else -1)


def w(s, left, right, flip):
    c, u = left
    d, v = right
    return 83+2*(not s or c ^ d == flip)+dot(u, v)


def contests():
    final = {(u, v): indexed(u, v) for u, v in product(CODES, repeat=2)}
    assert all(amount == 64+16*dot(u, v) for (u, v), amount in final.items())
    traces = 0
    tested = 0
    for s, c, d, flip in product(B, repeat=4):
        receipts = [0, 0]
        for p, r in product(CODES, repeat=2):
            q = tuple(tuple(queue(p[i] ^ (flip if i != j else 0), r[j], (c, d)[j])
                            for j in B) for i in B)
            results = [service(q, s, pref) for pref in CODES]
            traces += sum(result[0] for result in results)
            tested += len(results)
            (lengths,) = set(result[1] for result in results)
            for j in B:
                receipts[j] += 64*sum(lengths[j::2])
        for u, v in product(CODES, repeat=2):
            amount = 16*w(s, (c, u), (d, v), flip)
            for j, reader, writer in ((0, u, v), (1, v, u)):
                assert Q(receipts[j], 16)+final[reader, reader]+final[reader, writer] == amount
    print("service cases", tested, "distinct queue/arm/priority cases",
          service.cache_info().currsize, "maximal traces with multiplicity", traces)


def fits(c, p, r, flips, ring):
    heights = [0]
    for i, flip in enumerate(flips):
        j = (i+1) % len(c)

        def jump(a, b):
            return queue(p[a] ^ flip, r[b], c[b])-queue(p[b], r[b], c[b])

        delta = jump(i, j)
        assert (delta == -jump(j, i)) == (c[i] ^ c[j] == flip or p[i] ^ p[j] == flip)
        if delta != -jump(j, i):
            return False
        heights.append(heights[-1]+delta)
    return not ring or heights[-1] == 0


def topology():
    cases = 0
    for n, ring in product((3, 4), B):
        signs = tuple(product(B, repeat=n))
        for flips in product(B, repeat=n-1+ring):
            for c in signs:
                bad = sum(c[i] ^ c[(i+1) % n] ^ e for i, e in enumerate(flips))
                successes = sum(fits(c, p, r, flips, ring) for p in signs for r in signs)
                cases += 4**n
                if not ring:
                    assert successes * 2**bad == 4**n
                if ring and sum(flips) % 2:
                    assert successes == 0
                assert (successes == 4**n) == (bad == 0)
    print("path and loop assignments", cases)


def weights(s, n):
    a, b, c, d, e = (i**n for i in (86, 85, 84, 83, 82))
    good = a+2*b+c
    bad = c+2*d+e if s else good
    same = a+c if s else 2*a
    return good+bad, good, same, a


def tree(s, m, size):
    total, good, same, both = weights(s, m-1)
    return tuple(x**(size-1) for x in (Q(good, total), Q(total+good, 2*total),
                                      Q(same, total), Q(both, total)))


def ring_law(s, m, size):
    """Sum over both adapter orientations on each edge of a simple cycle."""
    a, b, c, d, e = (i**(m-1) for i in (86, 85, 84, 83, 82))
    good = a, b, c
    bad = (c, d, e) if s else good

    def trace(x, y, z):
        # Each row has entries x (self), y (two other ports), z (opposite).
        return (x+2*y+z)**size+(x-2*y+z)**size+2*(x-z)**size

    total = trace(*(x+y for x, y in zip(good, bad)))
    signed = trace(*(x-y for x, y in zip(good, bad)))
    return Q(trace(*good), total), Q(total-signed, 2*total), Q(4*a**size, total)

def crosscheck():
    # Independent arithmetic fixtures for the sums S,T,U with all weights
    # reduced by two. Translate their moments back by the binomial identity.
    reduced = [
        (8, 4, 2), (656, 332, 166), (53804, 27558, 13780), (4413896, 2287646, 1144072)]
    for n in range(4):
        assert weights(1, n)[:3] == tuple(
            sum(comb(n, k)*2**(n-k)*reduced[k][j] for k in range(n+1)) for j in range(3))
    checked = 0
    for s, m in product(B, (2, 5, 11)):
        for ring in B:
            z = good = odd = same = joint = lucky = 0
            for f in product(B, repeat=2+ring):
                for t in product(TYPES, repeat=3):
                    edges = [(t[i], t[(i+1) % 3], e) for i, e in enumerate(f)]
                    price = prod(w(s, *edge) for edge in edges)
                    mass = price**(m-1)
                    errors = sum(a[0] ^ b[0] ^ e for a, b, e in edges)
                    z += mass
                    good += mass*(errors == 0)
                    odd += mass*(sum(f) % 2)
                    same += mass*(len({u for _, u in t}) == 1)
                    joint += mass*(price == 86**len(f) and not errors)
                    if not ring:
                        lucky += mass*2**(2-errors)
                    for alt in TYPES:
                        # Contest at the middle site, with two fixed neighbours.
                        old = w(s, *edges[0])*w(s, *edges[1])
                        new = w(s, t[0], alt, f[0])*w(s, alt, t[2], f[1])
                        assert mass*fix(old, new, m) == (price//old*new)**(m-1)*fix(new, old, m)
                        checked += 1
                    old = w(s, *edges[0])
                    new = w(s, t[0], t[1], 1-f[0])
                    assert mass*fix(old, new, m) == (price//old*new)**(m-1)*fix(new, old, m)
                    checked += 1
            if ring:
                assert (Q(good, z), Q(odd, z), Q(joint, z)) == ring_law(s, m, 3)
            else:
                assert (Q(good, z), Q(lucky, 4*z), Q(same, z), Q(joint, z)) == tree(s, m, 3)
    print("detailed balance comparisons", checked)


def recovery(s, m, size, k):
    # One wrong adapter on a cycle, with endpoint types held fixed and
    # identical codes. Bound powers with outward-rounded integer arithmetic.
    low = 84 if s else 86
    p, q = fix(low, 86, m), fix(86, low, m)
    rho, contraction = p/(p+q), 1-p-q
    assert 0 <= contraction <= 1
    unit = 10**32
    down = up = unit
    for _ in range(k):
        down = (down*contraction.numerator)//contraction.denominator
        up = -((-up*contraction.numerator)//contraction.denominator)
    # Lower chance for the repaired link uses the upper power, and vice versa
    # for each already good link. Round the factors before exponentiation.
    def chance(a, b, ceil):
        def bound(x):
            y = unit*x
            return (-((-y.numerator)//y.denominator) if ceil else y.numerator//y.denominator)
        return Q(bound(rho*(1-Q(a, unit)))*bound(rho+(1-rho)*Q(b, unit))**(size-1),
                 unit**size)
    return chance(up, down, False), chance(down, up, True)


def display(*items):
    return " ".join(f"{float(x):.13g}" for x in items)


def uniform_repair():
    # No common timing code needed, even on a loop with a bad initial parity.
    m = 512
    r = Q(42, 43)
    for delta in (-1, 0, 1):
        lo, hi = 83+delta, 85+delta
        p, q = fix(lo, hi, m), fix(hi, lo, m)
        assert p >= Q(1, 43) and 0 <= q <= p*r**(m-1) and p+q <= 1
        assert fix(hi, hi, m) == Q(1, m)
    risk = 64*(r**511+r**512)
    assert risk < Q(1, 1250)
    print("arbitrary start, 64 adapters after 512 proposals each, lower bound", display(1-risk))


if __name__ == "__main__":
    contests()
    topology()
    crosscheck()
    uniform_repair()
    for s in (1, 0):
        print(("sender", "receiver")[1-s], "path: M universal incidental-or-better code both")
        for m in (64, 128, 256, 512, 1024):
            vals = tree(s, m, 64)
            if not s:
                assert vals[0] == Q(1, 2**63)
            print(m, display(*vals))
        print("ring M=512 universal, odd, both", display(*ring_law(s, 512, 64)))
        lower, upper = recovery(s, 512, 64, 400)
        assert 0 <= lower <= upper <= 1 and upper-lower < Q(1, 10**27)
        if s:
            assert lower > Q(999, 1000)
        else:
            assert upper < Q(1, 10**12)
        print("repair after 400 proposals/link", display(lower, upper))
