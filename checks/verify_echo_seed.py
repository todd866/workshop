"""Build a phase reference from the population's own reads, with no label oracle."""
from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations_with_replacement
from verify_echo_schedule import N, D, edges


def canonical(s, mark):
    # Label zero is for scoring only. Keep a marked rival distinct even at count zero.
    if mark == 0:
        return (s[0], *sorted(s[1:], reverse=True)), 0
    return (s[0], s[mark], *sorted(s[1:mark]+s[mark+1:], reverse=True)), 1


@lru_cache(None)
def transitions(s, mark):
    # Produce copy and vote paths split by match. Promote the current read to
    # the new candidate on a mismatch while searching for consecutive agreement.
    out = Counter()
    for x, num in enumerate(s):
        if not num:
            continue
        for vote in (False, True):
            raw = [n*n for n in s] if vote else [0]*5
            raw[x] += N*N-sum(raw)
            for i, n in enumerate(s):
                if not n:
                    continue
                for j, hits in enumerate(raw):
                    t = list(s)
                    t[i] -= 1
                    t[j] += 1
                    u, ref = canonical(t, x)
                    out[vote, x == mark, u, ref] += num*n*(N*N+20*hits)
    for vote in (True, False):
        check = Counter()
        for (v, _, u, _), w in out.items():
            if v == vote:
                check[canonical(u, 0)[0]] += w
        expected = Counter()
        for t, w, _ in edges(canonical(s, 0)[0], vote, False):
            expected[t] += w
        assert check == expected
    return out


def solve(strict, horizon=36, erase=0, den=1):
    states = [(N-sum(r), *reversed(r)) for r in combinations_with_replacement(range(N+1), 4)
              if sum(r) <= N]
    initial = [s for s in states if s[0] > s[1]]
    marked = {canonical(s, x) for s in states for x in range(5)}
    def step(row, vote):
        return {s: sum(w*row[t] for t, w, _ in edges(s, vote, strict)) for s in states}
    plain = {s: int(s[0] > s[1]) for s in states}
    fixed = []
    for h in range(1, horizon+1):
        now = step(plain, True)
        fixed = [now]+[step(row, False) for row in fixed]
        if h == 1:
            locked = seeking = {key: now[canonical(key[0], 0)[0]] for key in marked}
        else:
            scale = den**(h-2)
            new_lock, new_seek, first, pair = {}, {}, {}, {}
            for key in marked:
                hold = search = one = two = 0
                for (v, match, t, ref), w in transitions(*key).items():
                    u = canonical(t, 0)[0]
                    if strict and u[0] <= u[1]:
                        continue
                    if v:
                        if not match:
                            hold += w*plain[u]*scale
                    else:
                        one += w*locked[t, ref]
                        two += w*seeking[t, ref]
                        search += w*(locked if match else seeking)[t, ref]
                        if match:
                            hold += w*locked[t, ref]
                new_lock[key] = (den-erase)*hold+erase*one
                new_seek[key] = (den-erase)*search+erase*two
                if key[1] == 0:
                    first[key[0]], pair[key[0]] = den*one, den*two
            locked, seeking = new_lock, new_seek
        plain = step(plain, False)
    factor = den**(horizon-1)
    total = factor*D**horizon
    base = {s: factor*max(x[s] for x in fixed) for s in initial}
    assert all(0 <= p <= total for row in (locked, first, pair) for p in row.values())
    if erase == den:
        assert all(first[s] == pair[s] == factor*fixed[-1][s] for s in initial)
    if erase == 0:
        assert all(first[s] > base[s] and pair[s] > base[s] for s in initial)
        print('exceptions', [s for s in initial if first[s] >= pair[s]])
    print('strict', strict, 'erase', erase, den, 'first beats fixed, pair beats fixed, pair beats first',
          *(sum(x[s] > y[s] for s in initial) for x, y in
            [(first, base), (pair, base), (pair, first)]))
    if erase == 0:
        for s in [(11, 1, 0, 0, 0), (6, 5, 1, 0, 0), (4, 3, 2, 2, 1)]:
            print(s, *(round(float(F(x, total)), 8) for x in
                       (base[s], first[s], pair[s], locked[s, 0], locked[s, 1])))


if __name__ == '__main__':
    for continuous in (True, False):
        for erase, den in [(0, 1), (1, 2), (9, 10), (1, 1)]:
            solve(continuous, erase=erase, den=den)
