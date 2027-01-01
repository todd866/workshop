"""Exact survival with a single decision based on the last written label."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from fractions import Fraction as F
from verify_echo_renew import kernel

N = 12
H = 10
D = 25*N**4


@lru_cache(None)
def edges(s, v, strict=True):
    # Copy paths get two dummy factors of N for a common denominator.
    den = N**3 if v else N
    out = []
    totals = {}
    for j, x in enumerate(s):
        hits = x*(N*N+N*x-sum(y*y for y in s)) if v else x
        for i, n in enumerate(s):
            if not n:
                continue
            t = list(s)
            t[i] -= 1
            t[j] += 1
            t = (t[0], *sorted(t[1:], reverse=True))
            w = n*(den+20*hits)
            totals[t] = totals.get(t, 0)+w
            if not strict or t[0] > t[1]:
                out.append((t, w*(1 if v else N*N), j == 0))
    assert totals == kernel(s, v)
    return out


@lru_cache(None)
def suffix(s, word):
    if not word:
        return 1
    return sum(w*suffix(t, word[1:]) for t, w, _ in edges(s, word[0] == 'V'))


@lru_cache(None)
def oracle(s, h, k):
    if not h:
        return 1
    return max(sum(w*oracle(t, h-1, k-v) for t, w, _ in edges(s, v))
               for v in (False, True) if 0 <= k-v < h)


def solve(start, k):
    @lru_cache(None)
    def prefix(word):
        if not word:
            return {(start, False): 1}
        result = {}
        for (s, _), count in prefix(word[:-1]).items():
            for t, w, bit in edges(s, word[-1] == 'V'):
                key = t, bit
                result[key] = result.get(key, 0)+count*w
        return result

    fixed = []
    # All possible decision times and continuations.
    splits = {}
    for indices in combinations(range(H), k):
        word = ''.join('V' if j in indices else 'C' for j in range(H))
        score = suffix(start, word)
        fixed.append((score, word))
        for cut in range(1, H):
            first, last = word[:cut], word[cut:]
            row = [0, 0]
            for (s, bit), count in prefix(first).items():
                row[bit] += count*suffix(s, last)
            assert sum(row) == score
            splits.setdefault(first, []).append((*row, last))
    base, best = max(fixed)
    def policy(first):
        rows = splits[first]
        a, c, left = max(rows, key=lambda x: x[0])
        b, d, right = max(rows, key=lambda x: x[1])
        assert a+d-max(a+c, b+d) == min(a-b, d-c)
        return a+d, first, left, right, a+d-b-c
    single, first, left, right, loss = max(map(policy, splits))
    full = oracle(start, H, k)
    assert base <= single <= full <= D**H
    print(start, k, best, first, left, right,
          *(round(100*float(F(x, D**H)), 6) for x in (base, single, full)),
          'flip limit', round(float(F(single-base, loss)), 5) if loss else '-')
    assert base == single
    print("oracle gain", float(F(full-base, D**H)))
    prefix.cache_clear()


if __name__ == '__main__':
    for start in [(4, 3, 2, 2, 1), (6, 3, 2, 1, 0), (8, 1, 1, 1, 1)]:
        for votes in (1, 3, 5):
            solve(start, votes)


def audit(strict, horizon):
    states = [(N-sum(r), *reversed(r)) for r in combinations_with_replacement(range(N+1), 4)
              if sum(r) <= N and (not strict or N-sum(r) > r[-1])]
    previous = [{s: int(s[0] > s[1]) for s in states}]
    first = None
    count = violations = 0
    table = {(s, v): edges(s, v, strict) for s in states for v in (False, True)}
    for h in range(1, horizon+1):
        current = []
        for k in range(h+1):
            scores = {}
            for s in states:
                c = sum(w*previous[k][t] for t, w, _ in table[s, False]) if k < h else -1
                v = sum(w*previous[k-1][t] for t, w, _ in table[s, True]) if k else -1
                if 0 < k < h and s[0] > s[1]:
                    count += 1
                    if c > v:
                        violations += 1
                        if first is None:
                            first = h, k, s, float(F(c-v, D**h))
                scores[s] = max(c, v)
            current.append(scores)
        previous = current
    print('strict', strict, 'states', len(states), 'comparisons', count,
          'wait better', violations, 'first', first)


if __name__ == '__main__':
    for strict in (True, False):
        audit(strict, 36)


def one_vote(strict, h=36):
    states = [(N-sum(r), *reversed(r)) for r in combinations_with_replacement(range(N+1), 4)
              if sum(r) <= N and (not strict or N-sum(r) > r[-1])]
    def step(values, v=False):
        return {s: sum(w*values[t] for t, w, _ in edges(s, v, strict)) for s in states}
    no_vote = {s: int(s[0] > s[1]) for s in states}
    fixed = []
    suffix_table = {}
    adaptive = None
    for _ in range(h):
        now = step(no_vote, True)
        fixed = [now] + [step(x) for x in fixed]
        suffix_table[len(fixed)] = fixed
        later = step(adaptive) if adaptive else now
        adaptive = {s: max(now[s], later[s]) for s in states}
        no_vote = step(no_vote)
    gain, start = max((adaptive[s]-max(x[s] for x in fixed), s) for s in states if s[0] > s[1])
    base, when = max((x[start], i) for i, x in enumerate(fixed))
    mass = {start: 1}
    best = (base, 0, 0, 0, 0, 0)
    for cut in range(1, h-1):
        after = {}
        for s, count in mass.items():
            for t, w, _ in edges(s, False, strict):
                after[t] = after.get(t, 0)+count*w
        mass = after
        for threshold in range(1, N+1):
            rows = []
            for j in range(cut, h):
                score = [0, 0]
                for s, n in mass.items():
                    score[s[0] >= threshold] += n*suffix_table[h-cut][j-cut][s]
                assert sum(score) == fixed[j][start]
                rows.append((*score, j))
            a, c, early = max(rows, key=lambda x: x[0])
            b, d, late = max(rows, key=lambda x: x[1])
            best = max(best, (a+d, cut, threshold, early, late, a+d-b-c))
    # Exhaust the 630 possible fixed pairs of voting times.
    mass = {start: 1}
    pairs = []
    for i in range(h-1):
        def advance(vote):
            nxt = {}
            for s, n in mass.items():
                for t, w, _ in edges(s, vote, strict):
                    nxt[t] = nxt.get(t, 0)+w*n
            return nxt
        voted = advance(True)
        for j, tail in enumerate(suffix_table[h-i-1]):
            pairs.append((sum(n*tail[t] for t, n in voted.items()), i, i+1+j))
        mass = advance(False)
    pair, i, j = max(pairs)
    print('two votes', i, j, float(F(pair, D**h)))
    assert base < best[0] < adaptive[start] and pair > best[0]
    print('one', strict, start, 'fixed delay', when, 'cut, threshold, delays', best[1:5],
          'probabilities', *(float(F(x, D**h)) for x in (base, best[0], adaptive[start])),
          'flip', float(F(best[0]-base, best[-1])) if best[-1] else None)


if __name__ == '__main__':
    for mode in (True, False):
        one_vote(mode)
