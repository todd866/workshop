"""Compare consensus and corrected agreement without revealing the target."""
from fractions import Fraction as Q
from bisect import bisect_right
from itertools import accumulate
from random import Random
from verify_echo_switch import kernel, limits, weights, SCALE


def pairs(x):
    return sum(i*(i-1)//2 for i in x)


def norm(x, mode):
    w, d = weights(x, mode)
    return Q(sum(i*i for i in w), d*d)


def measure(model, values, hazard):
    # Expected next-state reward. Rounding an arbitrary potential is harmless.
    states, rows, den, swaps = model
    v = [int(SCALE*x) for x in values]
    a, b = hazard.numerator, hazard.denominator
    h = [0]*len(states)
    for _ in range(400):
        y = [w+z for w, z in zip(v, h)]
        seen = [sum(i*j for i, j in zip(row, y)) for row in rows]
        delta = [(4*(b-a)*t+a*sum(seen[j] for j in js))//(4*b*den)-z
                 for t, js, z in zip(seen, swaps, h)]
        if max(delta)-min(delta) <= 500:
            return Q(min(delta)-1, SCALE), Q(max(delta)+2, SCALE)
        h = [z+t for z, t in zip(h, delta)]
    raise AssertionError('bounds did not close')


def trials(states, swaps, policies, big, lengths=(100, 1000, 10000), repeats=120):
    """Explore rules on the same evolving panel. The evaluator alone sees the regime."""
    rng = Random(83716)
    starts = states.index((5, 0, 0, 0, 0))
    names = list(policies)
    tally = {}
    for length in lengths:
        for _ in range(repeats):
            state = starts
            for k in (0, 3):
                order = names.copy()
                rng.shuffle(order)
                adjusted, plain = {}, {}
                for name in order:
                    cdf, penalties = policies[name]
                    total = cost = 0
                    for _ in range(length):
                        cost += penalties[state]
                        if rng.randrange(10) < k:
                            state = swaps[state][rng.randrange(4)]
                        state = bisect_right(cdf[state], rng.randrange(big))
                        total += pairs(states[state])
                    adjusted[name] = total*10**8-cost
                    plain[name] = total
                for tag, scores in [('corrected', adjusted), ('raw', plain)]:
                    winner = max(order, key=scores.get)
                    key = length, k, tag, winner
                    tally[key] = tally.get(key, 0)+1
        for k in (0, 3):
            for tag in ('corrected', 'raw'):
                print(length, k, tag, [tally.get((length, k, tag, name), 0) for name in names])


def compare(n, s, hazards):
    a, b, u = Q(4, 5)*(1-s), Q(4, 5)*s, Q(1, 25)
    states, copy, den, swaps = kernel(n, 'copy', s)
    _, vote, big, _ = kernel(n, 'distinct', s)
    assert big % den == 0
    copy = [[z*(big//den) for z in row] for row in copy]
    raw = [Q(2*pairs(x), n*(n-1)) for x in states]
    score = {m: [(c-a*a*norm(x, m)-2*u*a-5*u*u+b*b)/(2*b)
                 for x, c in zip(states, raw)] for m in ('copy', 'distinct')}
    for m, rows in [('copy', copy), ('distinct', vote)]:
        for x, row in zip(states, rows):
            w, d = weights(x, m)
            expected = sum(t*c for t, c in zip(row, raw))/big
            assert expected-a*a*norm(x, m)-2*u*a-5*u*u+b*b == 2*b*(a*w[0]/d+b+u)
    policies = {}
    for split in sorted(set(map(pairs, states))):
        for way in (True, False):
            use = tuple((pairs(x) >= split) == way for x in states)
            label = ('ge' if way else 'lt')+str(split)
            if all(use) or not any(use):
                label = 'vote' if all(use) else 'copy'
            policies.setdefault(tuple(v and copy[i] != vote[i] for i, v in enumerate(use)), (label, use))
    runs = {}
    for hazard in hazards:
        table = {}
        for label, use in policies.values():
            rows = [v if z else c for z, c, v in zip(use, copy, vote)]
            model = states, rows, big, swaps
            values = [score['distinct' if z else 'copy'][i] for i, z in enumerate(use)]
            lo, hi = measure(model, values, hazard)
            truth = limits(model, hazard)
            assert lo <= truth[1] and truth[0] <= hi
            table[label] = (lo, hi, *measure(model, raw, hazard))
            if label in ('vote', 'copy', 'lt4') and label not in runs:
                penalties = [10**9*a*a*norm(x, 'distinct' if z else 'copy') for x, z in zip(states, use)]
                assert all(t.denominator == 1 for t in penalties)
                runs[label] = [list(accumulate(row)) for row in rows], list(map(int, penalties))
        best = max(table, key=table.get)
        naive = max(table, key=lambda k: table[k][2])
        assert all(table[best][0] > table[m][1] for m in table if m != best)
        assert all(table[naive][2] > table[m][3] for m in table if m != naive)
        print(n, s, hazard, len(table), best, naive, *(round(float(table[k][0]), 7)
              for k in ('copy', 'vote', best, naive)), 'raw', *(round(float(table[k][2]), 7)
              for k in ('copy', 'vote')))


    print(list(runs))
    trials(states, swaps, runs, big)
    for i in range(11):
        data = kernel(n, Q(i, 10), s)
        print('mix', i, float(limits(data, Q(3, 10))[0]))


if __name__ == '__main__':
    compare(5, Q(1, 10), [Q(i, 10) for i in (0, 1, 3, 5, 7, 9)])
