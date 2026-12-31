"""Exact checks for the four-reading example. Run with Python 3.10 or later."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product


if not __debug__:
    raise RuntimeError("Enable assertions")

B, T = 2, 108
GATES = tuple(product((0, 1), repeat=2))
ZERO, OWN, OTHER, ONE = GATES
TYPES = ZERO, ONE, OWN, OTHER


def queue(p, r, c):
    return (r-p)*(1-2*c)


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


def harvest(bits, both=False):
    # First subtraction pays for reading the output. The load receives
    # the square of the sum divided by two. The other port is retained.
    cash, work = B, 0
    history = []
    for x, y in zip(bits, bits[2:]):
        if not cash:
            break
        a, b = 1-2*x, 1-2*y
        useful, drain = (a+b)**2//2, (a-b)**2//2
        assert useful+drain == 2
        cash += useful + (drain if both else 0) - 1
        if cash > B:
            work += 1
            cash -= 1
        history.append(work)
    return history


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
        # If both ports supply the reserve, the waveform has no effect.
        for i in range(n):
            train = tuple(map(int, (s*6)[i:i+T+2]))
            assert harvest(train, both=True) == list(range(1, T+1))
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
        # Check the absorbing boundaries and every interior recurrence.
        h = [(1-ratio**i)/(1-ratio**64) for i in range(65)]
        assert h[0] == 0 and h[1] == reach and h[64] == 1
        assert all(h[i] == win*h[i+1]+(1-win)*h[i-1] for i in range(1, 64))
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


if __name__ == "__main__":
    laws = check_routes()
    assert laws[ZERO, ZERO] == 0 and laws[OWN, OWN] == Q(1, 4)
    mechanics()
    spectrum_control()
    costly, cheap = (2*(T//cost)-1 for cost in (24, 20))
    assert (costly, cheap) == (7, 9)
    print("both outputs available, step", Q(costly, costly+cheap))
