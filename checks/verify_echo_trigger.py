"""One vote, triggered by its own first read. Exact integer path weights."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement
from verify_echo_schedule import N, D, edges


@lru_cache(None)
def branch(s, vote, strict):
    # Split the transition by whether the FIRST read matched the reference.
    out = [Counter(), Counter()]
    for x, num in enumerate(s):
        if not num:
            continue
        raw = [n*n for n in s] if vote else [0]*5
        raw[x] += N*N-sum(raw)
        for j, hits in enumerate(raw):
            for i, count in enumerate(s):
                if not count:
                    continue
                t = list(s)
                t[i] -= 1
                t[j] += 1
                t = (t[0], *sorted(t[1:], reverse=True))
                if not strict or t[0] > t[1]:
                    out[x == 0][t] += num*count*(N*N+20*hits)
    expected = Counter()
    for t, w, _ in edges(s, vote, strict):
        expected[t] += w
    assert out[0]+out[1] == expected
    return out


def solve(strict, horizon=36):
    states = [(N-sum(r), *reversed(r)) for r in combinations_with_replacement(range(N+1), 4)
              if sum(r) <= N and (not strict or N-sum(r) > r[-1])]
    def step(values, vote, bit=None):
        return {s: sum(w*values[t] for b, row in enumerate(branch(s, vote, strict))
                       if bit is None or bit == b for t, w in row.items()) for s in states}
    terminal = {s: int(s[0] > s[1]) for s in states}
    plain = terminal
    fixed = []
    full = post = None
    pairs = []
    errors = (0, 1, 2, 3, 4, 5, 10)
    gated = {}
    for h in range(1, horizon+1):
        now = step(plain, True)
        if fixed:
            pairs = [step(x, True) for x in fixed]+[step(x, False) for x in pairs]
        fixed = [now]+[step(row, False) for row in fixed]
        wait = step(full, False) if full else now
        full = {s: max(now[s], wait[s]) for s in states}
        if h == 1:
            post = now
            gated = {e: now for e in errors}
        else:
            vm, vy = (step(plain, True, b) for b in range(2))
            wm, wy = (step(post, False, b) for b in range(2))
            post = {s: max(vm[s], wm[s])+max(vy[s], wy[s]) for s in states}
            scale = 10**(h-2)
            for e in errors:
                cm, cy = (step(gated[e], False, b) for b in range(2))
                gated[e] = {s: (10-e)*(scale*vm[s]+cy[s])+e*(scale*vy[s]+cm[s])
                            for s in states}
        plain = step(plain, False)
    scale = 10**(horizon-1)
    initial = [s for s in states if s[0] > s[1]]
    base = {s: max(x[s] for x in fixed) for s in initial}
    two = {s: max(x[s] for x in pairs) for s in initial}
    assert len(pairs) == horizon*(horizon-1)//2
    print('beats two fixed votes', sum(gated[0][s] > scale*two[s] for s in initial),
          'ties state plus bit', sum(gated[0][s] == scale*post[s] for s in initial))
    for s in initial:
        assert all(gated[e][s] <= scale*post[s] for e in errors)
        assert full[s] <= post[s] <= D**horizon
        assert gated[5][s] <= scale*base[s] <= scale*full[s]
        assert all(0 <= gated[e][s] <= scale*D**horizon for e in errors)
    print('continuous', strict, 'out of', len(initial))
    for e in errors:
        print(e, 'beats fixed and pre-read state control respectively',
              sum(gated[e][s] > scale*base[s] for s in initial),
              sum(gated[e][s] > scale*full[s] for s in initial))
    for s in [(11, 1, 0, 0, 0), (6, 5, 1, 0, 0)]:
        print(s, *(round(float(F(x, scale*D**horizon)), 8)
                   for x in [scale*base[s], scale*full[s], scale*two[s], scale*post[s], *(gated[e][s] for e in errors)]))


if __name__ == '__main__':
    for continuous in (True, False):
        solve(continuous)
