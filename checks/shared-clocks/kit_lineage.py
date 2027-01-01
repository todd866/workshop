"""Independent queue and policy checks for KIT_LINEAGE.md. All costs in 1/32."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb

from kit_mesh import FREE, ONE, ZERO, offsets, service, stars


def jam(b):
    return (1 - 2*Q(7, 8)**(b-1) + Q(3, 4)**(b-1))/2


def returns(b):
    lost = (10*b-Q(1, 2))*jam(b) - Q(b-1, 4)*jam(b-1)
    return 12*b+2, 14*b-2-32*lost


def wedge_check():
    # An ordinary column is one of eight equiprobable triples.
    # Track the presence of a path in either direction and count
    # double receipts into the column on completed loops.
    count = [1, 0, 0, 0]
    double = [0, 0, 0, 0]
    for n in range(1, 151):
        new, hits = [0]*4, [0]*4
        for old in range(4):
            for different, left, right in product(range(2), repeat=3):
                mask = 0 if not different or left == right else 1+left
                new[old | mask] += count[old]
                hits[old | mask] += double[old] + count[old]*(different and left and right)
        count, double = new, hits
        assert sum(count) == 8**n
        assert Q(count[3], 2*8**n) == jam(n+1)
        assert Q(double[3], 2*8**n) == Q(n, 8)*jam(n)
    print('wedge words and double receipts through 150 ordinary columns')


def queues(a, b, special, k):
    # Both potential donors remain in place. Add an independent copy.
    old = stars(a, b, 0, 0, k)
    row = old[:b] if special else old[b:2*b]
    grid = old + row
    trials = frozen = total = late = 0
    width = a+1
    for p in product(range(2), repeat=width+b):
        for sw in product(range(2), repeat=grid.count(FREE)):
            q = offsets(grid, width, b, p, sw)
            x = service(q, width, b, False)
            assert x == service(q, width, b, True)
            failure = x[a] < 5
            first = q[:b]
            last = q[-b:]
            wedge = {(u, v) for u, v in zip(first[1:], last[1:])}
            assert failure == (special and (1, -1) in wedge and (-1, 1) in wedge)
            if failure:
                assert x[a] == x[0] == 0
            else:
                assert x == (5,)*(width+b)
            gross = fees = 0
            for j, v in enumerate(last):
                # Direct paired-offer count. An agreement already paid once.
                cells = (v == 0) + min(x[a]+(v == 1), x[width+j]+(v == -1))
                if failure:
                    assert cells == (v == 0) + (v == first[j] == 1)
                else:
                    assert cells == 5+(v == 0)
                if failure and cells and v:
                    late += 1
                gross += 64*cells
                # Integrate the hidden initial latch of each paid gate.
                fees += 4*(v != 0 and row[j] != FREE)
            total += gross - (336+2)*b - fees
            frozen += failure
            trials += 1
    assert Q(frozen, trials) == (jam(b) if special else 0)
    assert Q(total, trials) == returns(b)[special], (a, b, special, Q(total, trials), returns(b))
    print('a,b,pivot,sign', (a, b, special, k), 'starts', trials,
          'frozen', frozen, 'later receipts', late, 'net', Q(total, trials))
    return trials


def marks(b, special):
    # Enumerate the two independent bits per paid gate conditional on
    # either starting sign of the row. One of four local inputs moves it.
    m = 1 if special else b-1
    for p in range(2):
        tally = [0]*(b+1)
        for word in product(range(4), repeat=m):
            count = sum((z//2 != p) and (z % 2 != int(special)) for z in word)
            tally[count] += 1
        assert tally == [comb(m, k)*3**(m-k) if k <= m else 0 for k in range(b+1)]


def policy(a, b):
    ordinary, pivot = returns(b)
    weights = []
    for d in range(b+1):
        good = Q(comb(b-1, d)*3**(b-1-d), 4**(b-1)) if d < b else 0
        bad = (Q(3, 4) if d == 0 else Q(1, 4) if d == 1 else 0)
        weights.append(((a-1)*good*ordinary + bad*pivot)/a)
    assert sum(weights) == ((a-1)*ordinary+pivot)/a
    assert weights[-1] == 0 and all(v > 0 for v in weights[2:-1])
    return weights[:-1]


def policies():
    tested = 0
    for b in range(3, 15):
        w = policy(b, b)
        threshold = 0 if b <= 6 else 1 if b <= 12 else 2
        unique = tuple(int(i >= threshold) for i in range(b))
        scores = [(sum(q*t for q, t in zip(w, rule)), rule) for rule in product(range(2), repeat=b)]
        best = max(v for v, _ in scores)
        assert [r for v, r in scores if v == best] == [unique]
        tested += len(scores)
        if b in (6, 7, 12, 13):
            # Expected original-unit returns conditional on zero or one mark.
            means = [w[d]*b/((b-1)*Q(comb(b-1, d)*3**(b-1-d), 4**(b-1)) +
                             (Q(3, 4) if not d else Q(1, 4)))/32 for d in (0, 1)]
            print('b', b, 'conditional returns', *(round(float(v), 7) for v in means))
    for b in range(13, 151):
        for a in (3, b-1, b, b+1):
            assert all(v < 0 for v in policy(a, b)[:2])
    assert policy(5, 6)[0] < 0 < policy(6, 6)[0]
    assert policy(11, 12)[1] < 0 < policy(12, 12)[1]
    assert policy(1000, 13)[1] > 0
    print('all scalar policies on reachable records', tested)


def power_interval(x, n, scale):
    """Outward-rounded integer bounds on scale*x**n, 0 <= x <= 1."""
    assert 0 <= x <= 1 and n >= 0
    lower, upper = scale, scale
    z = x*scale
    lo, hi = int(z), -(-z.numerator//z.denominator)
    while n:
        if n & 1:
            lower, upper = lower*lo//scale, -((-upper*hi)//scale)
        lo, hi = lo*lo//scale, -((-hi*hi)//scale)
        n //= 2
    return lower, upper


def transducers(b):
    """Count every sender and receiver separately, including unused table entries."""
    counts = Counter()
    for message in product(range(2), repeat=b):
        for decoder in product(range(2), repeat=2):
            action = tuple(decoder[x] for x in message)
            assert tuple(decoder[::-1][1-x] for x in message) == action
            counts[action] += 1
    assert sum(counts.values()) == 4*2**b and len(counts) == 2**b
    assert all(m == 2+(2**b if len(set(row)) == 1 else 0) for row, m in counts.items())
    return counts


def stationarity(b, carriers, counts):
    """Sum all tables, normalised by the optimum. No sampling or floating powers."""
    scale = 10**35
    gains = policy(b, b)
    peak = 346*b+sum(max(0, w) for w in gains)
    prob = [Q(comb(b-1, i)*3**(b-1-i), 4**(b-1)) for i in range(b)]
    totals = {key: [0, 0] for key in ('mass', 'useful', 'best', 'core', 'jam', 'constant',
                                     'paid', 'output')}
    for row in product(range(2), repeat=b):
        v = 346*b+sum(x*w for x, w in zip(row, gains))
        assert 0 < v <= peak
        bounds = tuple(t*counts[row] for t in power_interval(v/peak, carriers-1, scale))
        core = Q(b-1, b)*sum(p*x for p, x in zip(prob, row))
        block = Q(3*row[0]+row[1], 4*b)*jam(b)
        for key, amount in [('mass', 1), ('useful', not any(row[:2]) and any(row)),
                            ('best', v == peak), ('core', core), ('jam', block),
                            ('constant', len(set(row)) == 1), ('paid', v/32),
                            ('output', Q(1, 2) if len(set(row)) > 1 else row[0])]:
            for i in range(2):
                totals[key][i] += amount*bounds[i]
    intervals = {}
    for key in ('useful', 'best', 'core', 'jam', 'constant', 'paid', 'output'):
        lo, hi = totals[key]
        low, high = Q(lo, totals['mass'][1]), Q(hi, totals['mass'][0])
        assert 0 <= low <= high and high-low < Q(1, 10**20)
        intervals[key] = low, high
        print(b, carriers, key, '[%d,%d] * 10^-12' %
              (int(low*10**12), -((-high*10**12)//1)))
    baseline = Q(346*b, 32)
    original = sum(gains)/32
    matching = [z-baseline for z in intervals['paid']]
    shuffled = [z*original for z in intervals['output']]
    print('net work matched', *(round(float(t), 10) for t in matching),
          'shuffled', *(round(float(t), 10) for t in shuffled))
    if carriers == 1:
        assert intervals['useful'] == (Q(2**(b-2)-1, 2**(b+1)),)*2
        assert intervals['best'] == (Q(1, 2**(b+1)),)*2
        assert intervals['jam'] == (jam(b)/(2*b),)*2
        assert matching == shuffled
    if carriers == 10000:
        assert intervals['useful'][0] > Q(996, 1000)
        assert intervals['best'][1] < Q(44, 1000)
        assert intervals['jam'][1] < Q(23, 1000000)
        assert matching[0] > 3*shuffled[1]/2
    return intervals


def weights_check():
    for scale in (10, 1000):
        for t, n in product(range(20), range(31)):
            x = Q(t, 19)
            lo, hi = power_interval(x, n, scale)
            assert lo <= scale*x**n <= hi
    # Check balance of fixation fluxes against a direct finite sum.
    for x, y, m in product(range(1, 10), range(1, 10), range(2, 15)):
        forward = 1/sum(Q(x, y)**k for k in range(m))
        back = 1/sum(Q(y, x)**k for k in range(m))
        assert x**(m-1)*forward == y**(m-1)*back
    counts = transducers(13)
    for m in (1, 1000, 10000):
        stationarity(13, m, counts)


if __name__ == '__main__':
    weights_check()
    wedge_check()
    for b in range(3, 9):
        for special in (False, True):
            marks(b, special)
    print('queue trials', sum(queues(a, b, special, k)
          for a, b in ((3, 3), (3, 4), (4, 3))
          for k in (ZERO, ONE) for special in (False, True)))
    policies()
