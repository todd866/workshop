"""Finite phase storage versus fixed votes. Scores are integer path counts."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from verify_echo_seed import canonical, transitions
from verify_echo_schedule import N, D, edges

H = 36


def solve(strict):
    states = [(N-sum(r), *reversed(r)) for r in combinations_with_replacement(range(N+1), 4)
              if sum(r) <= N and (not strict or N-sum(r) > r[-1])]
    initial = [s for s in states if s[0] > s[1]]
    marked = {canonical(s, x) for s in states for x in range(5)}
    def step(values, vote):
        return {s: sum(w*values[t] for t, w, _ in edges(s, vote, strict)) for s in states}
    plain = [{s: int(s[0] > s[1]) for s in states}]
    fixed = []
    pairs = []
    oracle = [plain[0]]
    for _ in range(H):
        copied = [step(x, False) for x in oracle]
        voted = [step(x, True) for x in oracle]
        oracle = [copied[0]] + [{s: max(x[s], y[s]) for s in states}
                               for x, y in zip(copied[1:], voted)] + [voted[-1]]
        pairs = [step(x, True) for x in fixed]+[step(x, False) for x in pairs]
        fixed = [step(plain[-1], True)]+[step(x, False) for x in fixed]
        plain.append(step(plain[-1], False))
    assert len(pairs) == H*(H-1)//2
    base = {s: max(x[s] for x in fixed) for s in initial}
    gain = {s: max(x[s] for x in pairs)-base[s] for s in initial}
    assert min(gain.values()) > 0

    # Start by copying the first sample. Each subsequent step before the cap
    # has a locked, searching or already spent register. At cap+1 force voting.
    choices = {s: [] for s in initial}
    rows = {key: [(v, match, (t, ref), canonical(t, 0)[0], w)
                  for (v, match, t, ref), w in transitions(*key).items()
                  if not strict or t[0] > max(t[1:])] for key in marked}
    for cap in range(1, H):
        deadline = step(plain[H-cap-1], True)
        locked = seeking = {key: deadline[canonical(key[0], 0)[0]] for key in marked}
        for tick in range(cap, 1, -1):
            a, b = {}, {}
            for key, row in rows.items():
                hold = search = 0
                for v, match, t, u, w in row:
                    if v:
                        if not match:
                            hold += w*plain[H-tick][u]
                    else:
                        search += w*(locked if match else seeking)[t]
                        if match:
                            hold += w*locked[t]
                a[key], b[key] = hold, search
            locked, seeking = a, b
        for s in initial:
            for name, values in [('first', locked), ('confirm', seeking)]:
                score = sum(w*values[t] for v, _, t, _, w in rows[s, 0] if not v)
                if cap == 1:
                    assert score == fixed[1][s]
                assert 0 <= score <= D**H
                choices[s].append((score, cap, name))
    print('strict', strict)
    # Upper bound a lottery over precommitted vote counts by granting full
    # pre-draw counts and dynamic timing at each chosen vote count.
    def bound(s, extra):
        x = 1+extra/2
        y = [row[s] for row in oracle]
        return max(F(y[i]*(j-x)+y[j]*(x-i), j-i)
                   for i in (0, 1) for j in range(2, H+1))
    assert all(oracle[1][s] >= base[s] and oracle[2][s] >= base[s]+gain[s] for s in initial)
    print('caps by benefit per reserved interval',
          sorted({max(choices[s], key=lambda row: F(row[0]-base[s], row[1]))[1] for s in initial}))
    # Invert the budget constraint. A line touching the achievable upper
    # boundary gives a certificate for every lottery, including underspending.
    def crossing(s, score, report=False):
        y = [row[s] for row in oracle]
        if score <= y[1]:
            return F(0)
        assert score <= max(y)
        candidates = [(F((score-lo)*(j-i), hi-lo)+i, i, j)
                      for i, lo in enumerate(y) if lo < score
                      for j, hi in enumerate(y) if j > i and hi >= score]
        x, i, j = min(candidates)
        slope = F(y[j]-y[i], j-i)
        intercept = y[i]-i*slope
        assert intercept >= 0 and slope > 0 and intercept+x*slope == score
        assert all(value <= intercept+k*slope for k, value in enumerate(y))
        if report:
            print('witness', i, j, 'weight on upper', float((x-i)/(j-i)),
                  'success', float(F(score, D**H)))
        return 2*(x-1)
    common = []
    for idx, (_, cap, name) in enumerate(choices[initial[0]]):
        costs = [crossing(s, choices[s][idx][0]) for s in initial]
        common.append((min(costs)/cap, cap, name, initial[costs.index(min(costs))]))
    limit, life, rule, worst = max(common)
    print('common limit', float(limit), life, rule, worst)
    if strict:
        assert (life, rule, worst) == (9, 'confirm', (5, 2, 2, 2, 1))
        assert F(313931, 1000000) < limit < F(313932, 1000000)
        score = next(x for x, cap, n in choices[worst] if (cap, n) == (life, rule))
        assert crossing(worst, score, True) == limit*life
    else:
        assert limit == 0
        assert all(any(choices[s][i][0] <= oracle[1][s] for s in initial)
                   for i in range(len(common)))
    def premium(s, option):
        score, cap, _ = option
        return F(2*(score-base[s]), cap*gain[s])
    def best(s):
        return max(choices[s], key=lambda item: premium(s, item))
    print('shorter than 35, confirm, beats two at some cap',
          sum(best(s)[1] < 35 for s in initial),
          sum(best(s)[2] == 'confirm' for s in initial),
          sum(max(choices[s])[0] > base[s]+gain[s] for s in initial))
    for s in [(11, 1, 0, 0, 0), (6, 5, 1, 0, 0), (4, 3, 2, 2, 1)]:
        score, cap, name = best(s)
        print(s, name, cap, 'uncapped linear crossing', float(premium(s, best(s))),
              'base, two, choice, first35, confirm35',
              *(float(F(x, D**H)) for x in (base[s], base[s]+gain[s], score,
                                            choices[s][-2][0], choices[s][-1][0])))
    for rate in [F(1,100), F(1,20), F(1,10), F(1,4), F(1,2)]:
        winners = sum(any(rate*cap <= 2 and 2*(score-base[s]) > rate*cap*gain[s]
                          for score, cap, _ in choices[s]) for s in initial)
        ceilings = {(s, cap): bound(s, rate*cap)
                    for cap in range(1, min(35, int(2/rate))+1) for s in initial}
        pool = []
        for i, (_, cap, name) in enumerate(choices[initial[0]]):
            if rate*cap <= 2:
                margins = [choices[s][i][0]-ceilings[s, cap] for s in initial]
                pool.append((sum(m > 0 for m in margins), min(margins), cap, name))
        count, margin, cap, name = max(pool)
        print('rate', rate, winners, 'one rule vs oracle lottery', count, cap, name,
              'minimum margin', float(margin / D**H))


if __name__ == '__main__':
    solve(True)
    solve(False)
