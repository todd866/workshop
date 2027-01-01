"""Two-route work, finite reserves and neighbouring paid copies.

Python 3.10+. Integer and fraction checks except the example trajectory
which is rounded to 45 decimal digits. No random sampling.
"""
from collections import Counter
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from functools import cache
from itertools import product

from kit_relay import queue

if not __debug__:
    raise RuntimeError("Enable assertions")

B, T = 2, 108
GATES = tuple(product((0, 1), repeat=2))
ZERO, OWN, OTHER, ONE = GATES
TYPES = ZERO, ONE, OWN, OTHER


def queues(p, r, rules):
    return tuple(tuple(queue(p[i], r[j], rules[j][r[j]]) for j in range(2))
                 for i in range(2))


def jumps(q):
    return q[0][1]-q[1][1], q[1][0]-q[0][0]


def check_routes():
    laws = {}
    for left, right in product(TYPES, repeat=2):
        bad = 0
        for p, r in product(GATES, repeat=2):
            q = queues(p, r, (left, right))
            u, v = jumps(q)
            assert abs(u) <= 1 and abs(v) <= 1
            slip = u+v != 0
            assert slip == (p[0] != p[1] and left[r[0]] != right[r[1]])
            if slip:
                assert abs(u+v) == 2
                assert u == v
            for i in range(2):
                # At sink j's post m, receiver h pairs source i's
                # post m + q[j,h] - q[i,h].
                j = 1-i
                routes = [q[j][h]-q[i][h] for h in range(2)]
                assert abs(routes[1]-routes[0]) == 2*int(slip)
                if slip:
                    assert sorted(routes) == [-1, 1]
            bad += slip
        expected = (4 if left[0] != left[1] or right[0] != right[1]
                    else 8*int(left != right))
        assert bad == expected
        laws[left, right] = Q(bad, 16)
    return laws


def mechanics():
    # Exhaust all reachable interleavings for the short runs and imposed
    # local stop counts. Only energy failure on a sender lowers its cap.
    @cache
    def terminal(q, cap):
        @cache
        def go(x):
            debt = tuple(tuple(q[i][j]+x[i]-x[2+j] for j in range(2)) for i in range(2))
            assert all(abs(z) <= 1 for row in debt for z in row)
            ends = set()
            for k, limit in enumerate(cap):
                if x[k] == limit:
                    continue
                if k < 2:
                    if max(debt[k]) > 0:
                        continue
                    if x[k] >= 3:
                        m = x[k]-1
                        for h in range(2):
                            t = m+q[k][h]
                            assert x[2+h] >= t and x[1-k] >= t-q[1-k][h]
                elif min(row[k-2] for row in debt) < 0:
                    continue
                ends.update(go(x[:k]+(x[k]+1,)+x[k+1:]))
            return ends or {x[:2]}

        result = go((0, 0, 0, 0))
        go.cache_clear()
        return result

    for p, r, left, right in product(GATES, repeat=4):
        q = queues(p, r, (left, right))
        if sum(jumps(q)) == 0:
            assert terminal(q, (T+3,)*4) == {(T+3, T+3)}
        else:
            for t in range(1, 7):
                for i, j in product(range(1, t+1), repeat=2):
                    assert terminal(q, (3+i, 3+j, 3+t, 3+t)) == {
                        (3+min(i, j+1), 3+min(j, i+1))}
    print("queue/cap combinations, all legal posting orders", terminal.cache_info().currsize)


def harvest(bits):
    # First subtraction pays for reading the output. The load receives
    # the square of the sum divided by two. The other port is retained.
    cash, work = B, 0
    history = []
    for x, y in zip(bits, bits[2:]):
        if not cash:
            break
        a, b = 2*x-1, 2*y-1
        useful, drain = (a+b)**2//2, (a-b)**2//2
        assert useful+drain == 2
        cash += useful-1
        if cash > B:
            work += 1
            cash -= 1
        history.append(work)
    return history


def prefix(t, b):
    # Distribution over reserve and paid surplus, frozen on reaching zero.
    states = Counter({(b, 0): 1})
    yield states
    for _ in range(t):
        after = Counter()
        for (r, score), count in states.items():
            if not r:
                after[r, score] += 2*count
            else:
                after[r-1, score] += count
                after[min(b, r+1), score+(r == b)] += count
        states = after
        yield states


def marginal(t, b):
    data = list(prefix(t, b))
    alive = [sum(n for (r, _), n in d.items() if r) for d in data]
    assert all(sum(d.values()) == 2**k for k, d in enumerate(data))
    # The other end's first zero at j allows one more post here.
    out = Counter()
    for j in range(1, t+1):
        ways = (2*alive[j-1]-alive[j]) if j < t else 2*alive[j-1]
        m = min(j+1, t)
        for (_, score), count in data[m].items():
            out[score] += count*ways*2**(2*t-j-m)
    assert sum(out.values()) == 4**t
    return out


def controls():
    # Compare with independently tabulated survivor counts and their total scores.
    fixture = [(2,1), (3,3), (5,7), (8,15), (13,30), (21,58), (34,109), (55,201)]
    for states, ref in zip(list(prefix(8, 2))[1:], fixture, strict=True):
        assert (sum(n for (r, _), n in states.items() if r),
                sum(v*n for (r, v), n in states.items() if r)) == ref
    for t in range(1, 7):
        walks = [harvest(w) for w in product((0, 1), repeat=t+2)]
        raw = Counter(a[min(len(a), len(b)+1)-1] for a, b in product(walks, repeat=2))
        assert raw == Counter({k: 16*v for k, v in marginal(t, B).items()})
    assert harvest([0, 1]*(T+2))[:T] == list(range(1, T+1))
    assert harvest([0, 0, 1, 1]*T) == [0, 0]
    print("survival fixtures and all short raw waveform pairs passed")


def outputs(dist, price):
    den = sum(dist.values())
    mean = Q(sum((s//price)*n for s, n in dist.items()), den)
    odd = Q(sum(n for s, n in dist.items() if (s//price) % 2), den)
    assert 0 < mean < 1 and mean <= 9*odd
    return mean, odd

def paid_pairs(t, rate, cost):
    """Joint output histogram for two cheap parents conditional on a slip.

    Each sign differs from its two-back predecessor with probability rate.
    Split at the earlier exhaustion. The neighbour gets at most one more
    draw. Counts use a common denominator even on the unused suffix.
    """
    fail, base = rate.numerator, rate.denominator
    win = base-fail
    live, hist = Counter({(B, 0): 1}), Counter()

    def advance(states):
        after, dead = Counter(), Counter()
        for (r, w), n in states.items():
            if r == 1:
                dead[w//cost] += fail*n
            else:
                after[r-1, w] += fail*n
            after[min(B, r+1), w+(r == B)] += win*n
        return after, dead

    def collapse(states):
        a = Counter()
        for (_, w), n in states.items():
            a[w//cost] += n
        return a

    def add(a, b, rest):
        factor = base**rest
        for x, nx in a.items():
            for y, ny in b.items():
                hist[x, y] += factor*nx*ny

    for k in range(1, t+1):
        live, dead = advance(live)
        add(dead, dead, 2*(t-k))
        if k == t:
            tail = collapse(live)
            add(tail, tail, 0)
            add(dead, tail, 0)
            add(tail, dead, 0)
        else:
            extra, last = advance(live)
            tail = collapse(extra)+last
            add(dead, tail, 2*(t-k)-1)
            add(tail, dead, 2*(t-k)-1)
    assert sum(hist.values()) == base**(2*t)
    return +hist


def bid(rate):
    h = paid_pairs(T, rate, 20)
    weighted = sum(Q(7, 7+max(0, i+j-1))*v for (i, j), v in h.items())
    return Q(3, 4)*Q(7, 16)+Q(1, 4)*weighted/sum(h.values())


def threshold():
    # Validate the joint stop calculation against all short waveform pairs.
    for t in range(1, 7):
        seq = [harvest(w) for w in product((0, 1), repeat=t+2)]
        raw = Counter((u[min(len(u), len(v)+1)-1], v[min(len(v), len(u)+1)-1])
                      for u, v in product(seq, repeat=2))
        assert raw == Counter({k: 16*v for k, v in paid_pairs(t, Q(1, 2), 1).items()})
    assert bid(Q(0)) == Q(7, 16) and bid(Q(1)) == Q(37, 64)
    # Reconcile the separate one- and two-parent algorithms.
    h = paid_pairs(T, Q(1, 2), 20)
    m = marginal(T, B)
    for i in range(6):
        assert sum(v for (x, _), v in h.items() if x == i) == sum(
            v for x, v in m.items() if x//20 == i)
    print("fair input advance", float(bid(Q(1, 2))))
    lo, hi, unit = 0, 1000000, 1000000
    while hi-lo > 1:
        mid = (lo+hi)//2
        if bid(Q(mid, unit)) < Q(1, 2):
            lo = mid
        else:
            hi = mid
    for s in (lo, hi):
        v = bid(Q(s, unit))
        assert (v < Q(1, 2) if s == lo else v > Q(1, 2))
        print("crossing", s, "/", unit, float(v))


def spectrum_control():
    tapes = ("0011111110110101010101000000", "0111010100000000101111110101")
    spectra, triples, fourth = [], [], []
    fixation = []
    for s, dec, clumped in zip(tapes, (2797052, 184352942), (True, False), strict=True):
        n = len(s)
        assert n == 28 and s.count("1") == 14 and int(s[::-1], 2) == dec
        mismatch = [sum(s[i] != s[(i+k) % n] for i in range(n)) for k in range(n)]
        spectra.append(mismatch)
        assert min(mismatch[1:]) > 0 and mismatch[2] == 6
        double = sum(s[i] != s[(i+2) % n] and s[(i+1) % n] != s[(i+3) % n]
                     for i in range(n))
        assert double == (2 if clumped else 0)
        ensemble = [tuple(int(s[(i+k) % n]) ^ sign for k in range(n))
                    for i, sign in product(range(n), (0, 1))]
        # Shift invariance moves the first sample to zero. Retain repeated
        # coordinates. Even the three-point distributions must coincide.
        triples.append([Counter((v[0], v[j], v[k]) for v in ensemble)
                        for j, k in product(range(n), repeat=2)])
        fourth.append(Q(sum((-1)**sum(v[:4]) for v in ensemble), len(ensemble)))
        traces = [harvest(tuple(map(int, (s*6)[i:i+T+2]))) for i in range(n)]
        bids = set()
        for a, b in product(traces, repeat=2):
            x, y = a[min(len(a), len(b)+1)-1], b[min(len(b), len(a)+1)-1]
            if clumped:
                assert max(len(a), len(b)) <= 20 and max(x, y) <= 15
            else:
                assert len(a) == len(b) == T and 60 <= min(x, y) <= max(x, y) <= 64
            bids.add(max(0, x//20+y//20-1))
        (loser_bids,) = bids
        win = Q(3, 4)*Q(7, 16)+Q(1, 4)*Q(7, 7+loser_bids)
        assert win == (Q(37, 64) if clumped else Q(91, 192))
        ratio = (1-win)/win
        reach = (1-ratio)/(1-ratio**64)
        fixation.append(reach)
        print("clumped" if clumped else "spaced", "consecutive faults", double,
              "bids on slip", loser_bids, "step", win, "eventual", float(reach))
    assert spectra[0] == spectra[1]
    assert triples[0] == triples[1] and fourth == [Q(3, 7), Q(1, 7)]
    print("all", len(triples[0]), "relative triples match. Fourth moments", fourth)
    # Complementation and rotation leave the lag-2 fault pattern invariant
    # up to rotation. Reversal also preserves its adjacent-pair count.
    print("common lag mismatch counts", spectra[0][:15])
    ratio = fixation[0]/fixation[1]
    assert 1941 < ratio < 1942
    print("fixation ratio", float(ratio))


def front():
    # A slipped incumbent can submit no bid unless at least one
    # member pays for two copies. A solvent unbounded single bank
    # dominates the coupled, finitely supplied bank.
    r = Q(2, 3)**20
    assert r < Q(1, 3000)
    lower = Q(3, 4)*Q(7, 16)+Q(1, 4)*(1-2*r)
    assert lower > Q(23, 40)
    # Integer mass for the lower comparison walk. State 0 is lost,
    # state 64 is fixed. The probability of moving up is 23/40.
    ways = [0]*65
    ways[1] = 1
    for _ in range(2048):
        prev = ways
        ways = [40*prev[0]]+[0]*63+[40*prev[64]]
        for i in range(1, 64):
            ways[i-1] += 17*prev[i]
            ways[i+1] += 23*prev[i]
    assert sum(ways) == 40**2048
    hit = Q(ways[64], sum(ways))
    assert hit > Q(6, 23)-Q(1, 500_000) and hit/3 > Q(8695, 100000)
    print("front, conditional step lower, fixation floor, singleton floor",
          float(lower), float(hit), float(hit/3))
    # With largest-bid allocation, the constant family only wins
    # on a possible slip. On a tie also grant it the patch.
    assert Q(2, 3**64-1) < Q(1, 10**30)


def density(laws, rates, pack, starts, horizon=180):
    # X counts parents, L counts those entering the random pool. Values
    # are fractions of the entire population, not within-pool fractions.
    with localcontext() as ctx:
        ctx.prec = 45
        x = tuple(D(i)/sum(starts) for i in starts)
        loose = x
        for step in range(horizon+1):
            if step in (0, 1, 10, 50, 100, horizon):
                print(step, *(f"{v:.9g}" for v in (x[0], x[1], x[2]+x[3])))
            if step == horizon:
                break
            next_x, next_l = [], []
            for i, own in enumerate(TYPES):
                def dec(q):
                    return D(q.numerator)/q.denominator
                bad = sum(loose[j]*dec(laws[own, v]) for j, v in enumerate(TYPES))
                bad = loose[i]*bad/sum(loose) if sum(loose) else D(0)
                full, mean, odd = rates[own]
                # Sibling pairs have identical programmes. Even two identical
                # cheap gates can slip because their initial signs differ.
                bad += (x[i]-loose[i])*dec(laws[own, own])
                next_x.append((x[i]-bad)*full+bad*dec(mean))
                next_l.append((x[i]-bad)*(full % 2)+bad*dec(odd))
            total = sum(next_x)
            x = tuple(v/total for v in next_x)
            loose = tuple(v/total for v in next_l) if pack else x
        return x


if __name__ == "__main__":
    laws = check_routes()
    mechanics()
    controls()
    rates = {}
    dist = marginal(T, B)
    for price, pair in [(12, (ZERO, ONE)), (10, (OWN, OTHER))]:
        mean, odd = outputs(dist, price)
        print("price", price, "mean and odd on slip", float(mean), float(odd))
        print("exact numerator over 2^216", *(v*4**T for v in (mean, odd)))
        for gate in pair:
            rates[gate] = T//price, mean, odd
    mc, mf = rates[ZERO][1], rates[OWN][1]
    assert (27+mc)/4 < (30+mf)/4 < 8
    assert 9-8*Q(1, 5) == Q(74, 75)*Q(15, 2)
    front()
    threshold()
    spectrum_control()
    for packed in (False, True):
        print("siblings stay" if packed else "all pooled")
        final = density(laws, rates, packed, (11, 9, 40, 40))
        assert final[0] > D("0.99") if packed else final[0]+final[1] < D("0.001")
    print("equal starts")
    tie = density(laws, rates, True, (10, 10, 40, 40))
    assert tie[0] == tie[1]
