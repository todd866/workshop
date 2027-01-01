"""Exact response to eight independent memory contacts before a forced vote."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb
from verify_echo_seed import canonical, transitions
from verify_echo_schedule import N, D, edges

H = 36
states = [(N-sum(r), *reversed(r)) for r in combinations_with_replacement(range(N+1), 4)
          if N-sum(r) > r[-1]]
marked = {canonical(s, i) for s in states for i in range(5)}
rows = {key: [(v, m, (t, ref), canonical(t, 0)[0], w)
              for (v, m, t, ref), w in transitions(*key).items() if t[0] > max(t[1:])]
        for key in marked}


def step(values, vote):
    return {s: sum(w*values[t] for t, w, _ in edges(s, vote, True)) for s in states}


def baseline():
    plain = [{s: 1 for s in states}]
    values = [plain[0]]
    for _ in range(H):
        a = [step(x, False) for x in values]
        b = [step(x, True) for x in values]
        values = [a[0]]+[{s: max(x[s], y[s]) for s in states}
                         for x, y in zip(a[1:], b)]+[b[-1]]
        plain.append(a[0])
    def ceiling(s, n):
        y = [v[s] for v in values]
        return max([F(y[i]) for i in range(n+1)] +
                   [F((j-n)*y[i]+(n-i)*y[j], j-i)
                    for i in range(n) for j in range(n+1, H+1)])
    return plain, {n: {s: ceiling(s, n) for s in states} for n in (1, 2)}


def response(plain, flagged, detect=0):
    # Entries sum conditional scores over masks with k swaps. Every step
    # carries five bath outcomes, including when no exchange occurs.
    end = step(plain[H-10], True)
    lock = seek = {key: [end[canonical(key[0], 0)[0]]] for key in marked}
    for tick in range(9, 1, -1):
        n = 9-tick
        direct = [{}, {}]
        restart = {}
        for key, row in rows.items():
            a, b, c = ([0]*(n+1) for _ in range(3))
            for v, m, t, u, w in row:
                for k in range(n+1):
                    if v and not m:
                        a[k] += w*plain[H-tick][u]*comb(n, k)*5**n
                    if not v:
                        if m:
                            a[k] += w*lock[t][k]
                        b[k] += w*(lock if m else seek)[t][k]
                        c[k] += w*seek[t][k]
            direct[0][key], direct[1][key] = a, b
            if key[1] == 0:
                restart[key[0]] = c
        def contact(table):
            result = {}
            for key, line in table.items():
                s = canonical(key[0], 0)[0]
                cold = [5*x for x in restart[s]] if flagged else [
                    sum(table[canonical(s, i)][k] for i in range(5)) for k in range(n+1)]
                if detect:
                    assert not flagged and 0 <= detect <= 1
                    cold = [(1-detect)*x+detect*(y+4*z)
                            for x, y, z in zip(cold, line, restart[s])]
                result[key] = [x+y for x, y in zip([5*z for z in line]+[0], [0]+cold)]
            return result
        lock, seek = map(contact, direct)
    return {s: [F(sum(w*seek[t][k] for v, _, t, _, w in rows[s, 0] if not v),
                  5**8*comb(8, k)) for k in range(9)] for s in states}


def score(row, f):
    return sum(x*comb(8, k)*f**k*(1-f)**(8-k) for k, x in enumerate(row))


def cutoff(table, budget):
    bounds = []
    for s in states:
        row = [x-budget[s] for x in table[s]]
        assert row[0] > 0 > row[-1]
        signs = [x > 0 for x in row if x]
        assert sum(a != b for a, b in zip(signs, signs[1:])) == 1
        lo, hi = 0, 10**7
        while hi-lo > 1:
            mid = (hi+lo)//2
            if score(row, F(mid, 10**7)) > 0:
                lo = mid
            else:
                hi = mid
        bounds.append((lo, hi, s))
    return min(bounds)


if __name__ == '__main__':
    plain, ceilings = baseline()
    deadline = step(plain[H-10], True)
    for _ in range(9):
        deadline = step(deadline, False)
    silent, flagged = (response(plain, flag) for flag in (False, True))
    assert all(silent[s][0] == flagged[s][0] for s in states)
    for name, table in [('silent', silent), ('flagged', flagged)]:
        for n, budget in ceilings.items():
            print(name, n, 'nondecreasing steps', sum(x <= y for row in table.values()
                                                       for x, y in zip(row, row[1:])))
            for pct in (0, 1, 5, 10, 25, 50, 90, 100):
                margins = [(score(table[s], F(pct, 100))-budget[s], s) for s in states]
                print(pct, sum(x > 0 for x, s in margins), min(margins)[1],
                      round(float(min(margins)[0]/D**H), 8))
    print('negative flag differences', sum(a < b for s in states
          for a, b in zip(flagged[s], silent[s])))
    for name, table in [('silent', silent), ('flagged', flagged)]:
        for n, budget in ceilings.items():
            print(name, n, cutoff(table, budget))
    for pct in (1, 5, 10, 25, 50, 90, 100):
        deltas = [(score(flagged[s], F(pct, 100))-score(silent[s], F(pct, 100)), s)
                  for s in states]
        print('compare', pct, sum(x > 0 for x, _ in deltas), min(deltas)[1],
              float(min(deltas)[0]/D**H), max(deltas)[1], float(max(deltas)[0]/D**H))
    for s in states:
        assert flagged[s][-1] == deadline[s]
