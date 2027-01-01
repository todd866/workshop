"""Exact replay of KIT_ECHO.md. Python 3.10+, no simulation."""
from fractions import Fraction as F
from functools import cache
from itertools import product
import kit_freight as K

if not __debug__:
    raise RuntimeError("enable assertions")
G = range(256)
X = 36  # twice the work-ticket capacity
WIN = (81, 145)
STAGES = ((0, 192), (64, 128), (65, 80, 129, 144), WIN)
SCALE = 10**36


def sign(x, side):
    return (x >> (6+side)) & 1


def gift(x, y, side):
    """Twice the remote work per three pickups, x transmits to y."""
    m = (x >> (3*side)) & 7
    solo = (m >> (1-side)) & 1
    early = (m >> side) & 1
    late = m & 4
    opposite = sign(x, side) != sign(y, 1-side)
    return 3*solo + (3 if late else 6*early*opposite)


def work(l, x, r):
    return 12 - 2*(x % 64).bit_count() + gift(l, x, 0) + gift(r, x, 1)


def physical():
    # Represent amplitudes as (a,b)/sqrt(d). Every accepted move rotates
    # each occupied packet, then collects from one slot and may fill the other.
    trials = 0
    for s, m, tx, rx, start in product(K.SIDES, K.MASKS, K.SIDES, K.SIDES, K.BANKS):
        moves = K.path(start, 12)
        for cut in range(6):
            order = moves[cut:]+moves[:cut]
            slot = (0, 0, 1)
            take, private = [], []
            for i, bank in order:
                a, b, d = slot
                z = -1 if (tx if i == s else rx) else 1
                slot = (a-z*b, b+z*a, 2*d)
                u, v, den = slot
                assert (u*u+v*v)*d == (a*a+b*b)*den
                assert (u+z*v, v-z*u) == (2*a, 2*b)
                if i != s:
                    take.append(F(6*u*u, den))
                    slot = (0, 0, 1)
                elif K.on(m, bank):
                    private.append(0)
                    slot = (1, 0, 1)
                else:
                    private.append(2)
            x = (m << (3*s)) | (tx << (6+s))
            y = rx << (7-s)
            for k in range(1, len(take)-2):
                assert sum(take[k:k+3]) == gift(x, y, s)
                assert sum(private[k:k+3]) == 6-2*m.bit_count()
                trials += 1
    print(trials, "rolling three-move comparisons")


def literal(n, i, x, y):
    def site(j):
        return x if j % n < i else y

    def w(j):
        return work(site(j-1), site(j), site(j+1))

    up = down = 0
    for j in range(n):
        for k in (-1, 1):
            if site(j+k) == site(j):
                continue
            z = X+w(j+k)-w(j-k)
            assert 0 < z < 2*X
            if site(j) == y:
                up += z
            else:
                down += z
    return up, down


def profile(x, y):
    assert x != y

    def weights(a, b):
        return 72+2*(work(b, a, b)-work(b, b, b)), work(b, a, a)+work(a, a, b)
    a, l = weights(x, y)
    e, r = weights(y, x)
    u, d = 72+l-2*work(y, y, y), 72+r-2*work(x, x, x)
    return ((a, 72), (u, 72+r-l), (u, d), (72+l-r, d), (72, e))


def neighbors(x):
    return [x ^ (1 << b) for b in range(8)]


def check():
    pairs = {(x, y) for x in WIN for y in G if x != y}
    pairs.update((x, y) for y in G for x in neighbors(y))
    for x, y in pairs:
        t = profile(x, y)
        assert t == profile(x ^ 192, y ^ 192)
        for n in (7, 10):
            seq = t[:2] + (t[2],)*(n-5) + t[-2:]
            for i, z in enumerate(seq, 1):
                assert literal(n, i, x, y) == z
    assert [x for x in G if work(x, x, x) == max(work(z, z, z) for z in G)] == [91, 155]
    assert work(81, 81, 81) == 20 and work(91, 91, 91) == 22
    for n in (31, 32):
        bad = [y for y in G if y != 81 and n*stats(n, profile(81, y))[0] <= 1]
        assert bad == ([145, 147, 153] if n == 31 else [145])
        assert stats(n, profile(81, 145))[0] == F(5, 9*n-11)
    print(len(pairs), "oriented pairs", "n=32 versus hoarder and mirror",
          *(float(stats(32, profile(81, y))[0]) for y in (0, 64, 145)))


@cache
def stats(n, t):
    """Fixation and mean number of vacancy draws until either boundary."""
    a = h = F(1)
    delay = total = F(0)
    for u, d in t[:2] + (t[2],)*(n-5) + t[-2:]:
        a *= F(d, u)
        h += a
        delay = (d*delay+2*n*X)/u
        total += delay
    return 1/h, total/h

def route(n, k):
    """Round down the mass of the ten allowed states. Escape loses credit."""
    stage = {x: i for i, group in enumerate(STAGES) for x in group}
    transition = []
    t_max = F(0)
    for group in STAGES:
        rows = []
        for x in group:
            r = [F(0)]*4
            r[stage[x]] = 1
            for y in neighbors(x):
                p, length = stats(n, profile(y, x))
                t_max = max(t_max, length)
                r[stage[x]] -= p/8
                if y in stage:
                    r[stage[y]] += p/8
            assert min(r) >= 0 and sum(r) <= 1
            rows.append(r)
        assert all(r == rows[0] for r in rows)
        transition.append([int(SCALE*p) for p in rows[0]])
    row = [SCALE, 0, 0, 0]
    for _ in range(k):
        row = [sum(u*v for u, v in zip(row, col))//SCALE for col in zip(*transition)]
    return F(row[-1], SCALE), t_max

def opening():
    # Each entry gives the signs of u-d for the steps that leave the
    # listed stage. A neutral move while silent exchanges A and B.
    stage = {x: i for i, group in enumerate(STAGES) for x in group}
    for x, t in stage.items():
        for y in neighbors(x):
            z = stage.get(y, -1)
            u, d = profile(y, x)[2]
            if {z, t} == {0, 1}:
                assert profile(y, x) == ((72, 72),)*5
            elif t in (1, 2) and z == t+1:
                assert profile(y, x) == ((68, 72), (74, 76), (74, 70), (68, 70), (72, 76))
            else:
                assert u < d
    for x in (0, 64):
        print("at 32 sites, 81 into", x, "then reverse",
              float(stats(32, profile(81, x))[0]), float(stats(32, profile(x, 81))[0]))


def drift_check():
    def frame(t):
        return (1-t*t)/(1+t*t), 2*t/(1+t*t)

    def rotate(z, a):
        c, s = z
        x, y = a
        return c*x-s*y, s*x+c*y

    def kick(x, y, z, sign):
        # Numerators only. Each kick divides both outputs by sqrt(2).
        a = rotate((z[0], -z[1]), y)
        b = rotate(z, x)
        return tuple(v-sign*w for v, w in zip(x, a)), tuple(v+sign*w for v, w in zip(y, b))

    sample = [frame(F(i, 10)) for i in range(-4, 5)]
    count = 0
    for v, z, t, first, second in product(sample, sample, sample, (-1, 1), (-1, 1)):
        x, y = kick(v, (0, 0), z, first)
        r, s = kick(x, y, t, second)
        c = sum(a*b for a, b in zip(z, t))
        assert sum(a*a for a in r+s) == 4
        assert sum(a*a for a in r)/4 == (1-first*second*c)/2
        count += 1
    types = {profile(81, y) for y in G if y not in WIN}
    assert len(types) == 59
    for t in types:
        pessimistic = tuple((25*u-12, 25*d+12) for u, d in t)
        (a, b), (c, e), (u, d), _, _ = pessimistic
        p, q, r = F(b, a), F(e, c), F(d, u)
        assert all(min(w) > 0 for w in pessimistic) and r < 1
        assert p*q+(1-r)*(1+p-64) < 1
        # Only ratios matter here. Unscaled holding times would be incorrect.
        prod = total = F(1)
        for i, j in pessimistic[:2]+(pessimistic[2],)*59+pessimistic[-2:]:
            prod *= F(j, i)
            total += prod
        assert total < 64
    print(count, "two-kick frame checks,", len(types), "pessimistic profiles")

if __name__ == "__main__":
    physical()
    check()
    opening()
    drift_check()
    n = 1024
    k = 32*n
    r, delay = route(n, k)
    assert r > F(999575, 10**6) and delay < 836113
    p = F(1, 10**14)
    lower = r-k*p*delay-F(2, k)
    assert lower > F(9992, 10000)
    print("isolated route lower", float(r), "max mean vacancies", float(delay))
    print("first visit lower", float(lower), "by", 2*k/p, "vacancies")
