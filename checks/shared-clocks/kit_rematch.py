"""Finite checks for local timing competition, Python 3.10+.

All selection comparisons are integer or rational. The finite-time bounds use
downward fixed-point rounding at each step, with a proved additive error.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import lcm, prod

from kit_birth import MOTIF, slips
from kit_recharge import harvest

if not __debug__:
    raise RuntimeError("Enable assertions")


def sign(i):
    return MOTIF[i % 8]


def waveform(c, a, b):
    return tuple(sign(i+(a if i < c else b)) for i in range(110))


def brood(x, p, first, gap):
    times = list(range(first, 109, gap))
    return tuple((p ^ (k % 2), x[k+1]) for k in times[:len(times)//2*2])


def conflicts(row):
    counts = Counter(row)
    return counts[0, 0]*counts[1, 1]+counts[0, 1]*counts[1, 0]


def valid(u, v):
    return not slips(*zip(u, v))


def round_robin(n):
    assert n % 2 == 0 and n >= 2
    m = n-1
    for j in range(m):
        yield [(m, j)]+[((j+i) % m, (j-i) % m) for i in range(1, n//2)]


def matching_checks():
    fixture = [
        [(5, 0), (1, 4), (2, 3)], [(5, 1), (2, 0), (3, 4)],
        [(5, 2), (3, 1), (4, 0)], [(5, 3), (4, 2), (0, 1)],
        [(5, 4), (0, 3), (1, 2)],
    ]
    assert list(round_robin(6)) == fixture
    for n in range(2, 25, 2):
        seen = Counter()
        for matching in round_robin(n):
            assert sorted(i for pair in matching for i in pair) == list(range(n))
            seen.update(tuple(sorted(pair)) for pair in matching)
        assert seen == Counter(combinations(range(n), 2))


def schedule_checks():
    high, cases, hist = 0, 0, Counter()
    for cut, a, b in product(range(111), range(8), range(8)):
        x = waveform(cut, a, b)
        fast = brood(x, 0, 9, 9)
        assert len(fast) == 12 and min(Counter(fast).values()) >= 2
        assert len(set(fast)) == 4
        assert len(harvest(x)) <= 13
        hist[conflicts(fast)] += 1
        # Greedy earliest feasible releases maximise the number of copies
        # of a fixed type. Moving a release earlier never blocks later ones.
        for p, r in product(range(2), repeat=2):
            next_k, count = 9, 0
            for k in range(9+p, 109, 2):
                if k >= next_k and x[k+1] == r:
                    count += 1
                    next_k = k+9
            high = max(high, count)
        for first in (9, 10):
            slow = brood(x, 0, first, 10)
            assert len(slow) == 10 and len(set(slow)) == 2
            assert conflicts(slow) == 0
        cases += 1
    assert high == 9 and min(hist) == 16 and max(hist) == 20
    print("waveform cases", cases, "largest single type", high, "fast conflicts", dict(hist))
    # A change between the second and third fast releases. Sample j
    # at index 10+9*j, so absolute offsets 6 and 4 give phases 0 and 6.
    x = waveform(28, 6, 4)
    fast = brood(x, 0, 9, 9)
    assert "".join(str(u[1]) for u in fast) == "000010110100"
    for H in (1, 2, 3, 8):
        row = fast*H
        B = conflicts(row)
        assert B == 16*H**2
        saved = sum(valid(row[i], row[j]) for m in round_robin(len(row)) for i, j in m)
        assert saved == (12*H-1)*6*H-B
        threshold = Q(12*H-1, 16*H)
        assert 6*H-threshold*Q(B, 12*H-1) == 5*H
        if H == 2:
            assert threshold == Q(23, 32)
            print("sharp two-parent crossover", threshold)
    # Counterexample to allowing pooling of individual copies.
    witness = None
    for a in range(8):
        x = waveform(110, a, a)
        ts = []
        for k in range(9, 109):
            if x[k+1] == 0 and (not ts or k-ts[-1] >= 9):
                ts.append(k)
        if len(ts) == 11:
            witness = a, ts
            break
    assert witness is not None
    print("odd submissions, common receiver", witness)


def response(row):
    n = len(row)
    raw = Q(n, 2)-Q(conflicts(row), n-1)
    assert (raw == 10 or raw <= 10-Q(1, 19))
    # A balanced finite assay can obtain the ticket count without
    # reading any sign or knowing whether the pair has a clock.
    paid = sum(valid(row[i], row[j]) for m in round_robin(n) for i, j in m)
    assert raw == Q(paid, n-1)
    assert 9177 % (n-1) == 0 and n in (20, 22, 24)
    tickets = (n-1+paid)*(9177//(n-1))
    assert Q(tickets, 13*9177) == (1+raw)/13
    return (1+raw)/13


def local_race(factors, states, index, target, depth, mass):
    """One uniformly chosen site fills from a local lottery on four proposals.

    Group the states by the sites outside the proposed slot. Within such a
    group the coefficients are identical for all four initial values.
    """
    N, size, scale = len(states[0]), len(states), 10**16
    groups = []
    worst = Q(1)
    for i, s in enumerate(states):
        for j in range(N):
            if s[j]:
                continue
            group = tuple(index[s[:j]+(q,)+s[j+1:]] for q in range(4))
            eligible = [prod(factors[t][max(0, j-1):j+1])**depth for t in group]
            total = sum(eligible)
            per = (9177*13)**(depth*(1 if j in (0, N-1) else 2))
            draws = [q*per for q in eligible]
            assert all(q.denominator == 1 and q > 0 for q in draws)
            assert (sum(draws).numerator-1).bit_length() <= 1090
            worst = min(worst, total/4)
            weights = tuple(int(v*scale/total) for v in eligible)
            assert 0 <= scale-sum(weights) < 4
            groups.append((*group, *weights))
    assert 4*len(groups) == N*size
    print("race depth", depth, "least per-proposal acceptance if retried", float(worst))
    v = [int(g)*scale for g in target]
    for n in range(1, 2049):
        w = [0]*size
        for a,b,c,d,x,y,z,t in groups:
            u = x*v[a]+y*v[b]+z*v[c]+t*v[d]
            w[a] += u
            w[b] += u
            w[c] += u
            w[d] += u
        v = [u//(scale*N) for u in w]
        if n in (64, 256, 1024, 2048):
            low, high = min(v), max(v)+5*n
            assert low <= mass*scale <= high
            print("lotteries", n, "depth", depth, "any start, bounds / 10^16", low, high)
            if n == 256 and depth == 32:
                # Two bounded rejection samplers per lottery.
                assert Q(low, scale)-Q(512, 2**64) > Q(9625, 10000)
                assert Q(high, scale)+Q(512, 2**64) < Q(9629, 10000)


def chain():
    # Five heterogeneous, fixed source ports. The same brood is used as
    # the template for both adjacent edge assays. Each trial has fresh fuel.
    ports = [(0, 0, 4, 110), (1, 2, 7, 66), (1, 4, 3, 31),
             (0, 5, 7, 70), (1, 7, 6, 110)]
    rules = list(product((9, 10), repeat=2))
    menus = [[brood(waveform(c, a, b), p, f, g) for f, g in rules]
             for p, a, b, c in ports]
    N = len(ports)
    edges = [{(a, b): response(menus[j][a]+menus[j+1][b])
              for a, b in product(range(4), repeat=2)} for j in range(N-1)]
    assert all(max(e.values()) == Q(11, 13) for e in edges)
    states = list(product(range(4), repeat=N))
    index = {s: i for i, s in enumerate(states)}
    factors = [tuple(e[s[j], s[j+1]] for j, e in enumerate(edges)) for s in states]
    target = []
    for s, f in zip(states, factors, strict=True):
        row = sum((menus[j][a] for j, a in enumerate(s)), ())
        # Test the derived global criterion independently of edge scores.
        clock = any(len({x[b] for x in row}) == 1 for b in (0, 1))
        target.append(clock and len(row) == 10*N)
        assert target[-1] == (prod(f) == Q(11, 13)**(N-1))
    assert sum(target) == 2
    # If both mixer outputs can fund copies, every pair succeeds.
    # Count the same two clock configurations under that stationary law.
    other = [prod(1+(len(menus[j][s[j]])+len(menus[j+1][s[j+1]]))//2
                  for j in range(N-1))**32 for s in states]
    control = Q(sum(w for w, g in zip(other, target, strict=True) if g), sum(other))
    assert control <= 2*Q(11, 13)**128
    print("both outputs, stationary mass of the same two clocks", float(control))
    print("line states", len(states), "global optima", [s for i,s in enumerate(states) if target[i]])
    base = [prod(f) for f in factors]
    # A site and one of four proposals are uniform. Acceptance uses only
    # the candidate's incident-edge returns. Store the nontrivial moves.
    moves = []
    for i, s in enumerate(states):
        for j, old in enumerate(s):
            def local(t):
                return prod(factors[t][max(0, j-1):j+1])
            for new in range(old+1, 4):
                t = index[s[:j]+(new,)+s[j+1:]]
                assert base[i]*local(t) == base[t]*local(i)
                moves.append((i, t, local(t), local(i)))
    print("bidirectional local changes", len(moves))
    D = lcm(*(r.denominator for _, _, a, b in moves for r in (a, b)))
    full = [int(r*D**(N-1)) for r in base]
    assert all(Q(f, D**(N-1)) == r for f,r in zip(full, base, strict=True))
    for depth in (1, 4, 8, 16, 32, 64):
        total = sum(w**depth for w in full)
        mass = Q(sum(w**depth for w, g in zip(full, target, strict=True) if g), total)
        print("depth", depth, "stationary optimal mass", float(mass))
        if depth in (16, 32):
            local_race(factors, states, index, target, depth, mass)
        if depth == 32:
            assert Q(9626, 10000) < mass < Q(9627, 10000)
        if depth != 8:
            continue
        den = N*4*D**depth
        weighted = [(i, t, int(a*D)**depth, int(b*D)**depth) for i, t, a, b in moves]
        stay = [den]*len(states)
        for i, t, a, b in weighted:
            stay[i] -= a
            stay[t] -= b
        assert min(stay) > 0
        # Backwards from the event of being optimal at the specified
        # attempt, not the event of having visited it by then.
        scale = 10**18
        vals = [int(g)*scale for g in target]
        for n in range(1, 1025):
            nxt = [s*v for s,v in zip(stay, vals, strict=True)]
            for i, t, a, b in weighted:
                nxt[i] += a*vals[t]
                nxt[t] += b*vals[i]
            vals = [z//den for z in nxt]
            if n in (64, 256, 1024):
                low, high = min(vals), max(vals)+n
                assert low <= mass*scale <= high
                print("attempts", n, "any start, bounds / 10^18", low, high)


if __name__ == "__main__":
    matching_checks()
    schedule_checks()
    chain()
