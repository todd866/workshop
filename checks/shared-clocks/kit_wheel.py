"""Exact reader search and work comparisons. Python 3.10+, standard library."""
from fractions import Fraction as F
from itertools import product, permutations
from functools import cache

if not __debug__:
    raise RuntimeError("enable assertions")

# Signs 0 and 1 are the physical directions. m empty states, followed by
# one held state for each sign. Rows are indexed by (current state, kick).
# From empty, entry m means store. Other entries unload to that empty state.
# From held, the next kick always leaves the rotor empty.
def successors(w, state, s):
    m = len(w)//2 - 2
    j = w[2*state+s]
    return m+s if j == m else j


def efficient(w, fav):
    # All reachable recurrent classes, including arbitrary empty initial labels.
    # State here means JUST BEFORE a kick and includes the upcoming sign.
    m = len(w)//2-2
    size = len(w)
    reach = []
    bad = 0
    for i, j in enumerate(w):
        s = i % 2
        nxt = m+s if j == m else j
        if i < 2*m and ((j == m) != (s == fav)):
            bad |= 1 << i
        reach.append(3 << (2*nxt) if s == fav else 1 << (2*nxt+fav))
    # A wrong decision in a closed communicating class has positive frequency.
    for k in range(size):
        mask = 1 << k
        rk = reach[k]
        for i in range(size):
            if reach[i] & mask:
                reach[i] |= rk
    for i in range(2*m):
        if (bad >> i) & 1 and (reach[i] >> i) & 1:
            if all((reach[j] >> i) & 1 for j in range(size) if (reach[i] >> j) & 1):
                return False
    return True


def rules(m):
    for empty in product(range(m+1), repeat=2*m):
        for full in product(range(m), repeat=4):
            yield empty+full


def predicted():
    out = set()
    for o, p, q in permutations(range(3)):
        for cp, sp in ((o, o), (p, o), (o, p)):
            for cq, sq in ((o, o), (q, o), (o, q)):
                a = [None]*3
                a[o], a[p], a[q] = (3, 3), (3, sp), (sq, 3)
                out.add(sum(a, ())+(p, cp, cq, q))
    return out


def enumerate_rules():
    for m in range(1, 4):
        total = 0
        found = set()
        for w in rules(m):
            total += 1
            if efficient(w, 0) and efficient(w, 1):
                found.add(w)
        winners = len(found)
        print("empty states, candidates, winners", m, total, winners)
        expected = predicted() if m == 3 else set()
        if found != expected:
            print("missed", list(expected-found)[:4], "extra", list(found-expected)[:4])
        assert found == expected

@cache
def components(w, fav):
    # Rows are (rotor, incoming direction), and transitions draw the next
    # direction. Include all starting labels, even disconnected ones.
    m = len(w)//2-2
    steps, pay = [], []
    for i in range(len(w)):
        state, s = divmod(i, 2)
        nxt = successors(w, state, s)
        steps.append([2*nxt, 2*nxt+1] if s == fav else [2*nxt+fav]*2)
        if state < m:
            pay.append(1 if nxt < m else 0)
        else:
            pay.append(2 if state == m+s else 0)
    edges = [{i, *row} for i, row in enumerate(steps)]
    for k in range(len(w)):
        for i in range(len(w)):
            if k in edges[i]:
                edges[i] |= edges[k]
    sinks = {tuple(sorted(t)) for t in edges if all(edges[j] == t for j in t)}
    got = []
    for sink in sorted(sinks):
        # Stationary equations for this closed class.
        mat = [[F(steps[j].count(i)-2*(i == j)) for j in sink]+[F(0)]
               for i in sink]
        mat[-1] = [F(1)]*(len(sink)+1)
        for i in range(len(sink)):
            j = next(j for j in range(i, len(sink)) if mat[j][i])
            mat[j], mat[i] = mat[i], mat[j]
            a = mat[i][i]
            mat[i] = [z/a for z in mat[i]]
            for j in range(len(sink)):
                if i != j and mat[j][i]:
                    mat[j] = [x-mat[j][i]*y for x, y in zip(mat[j], mat[i])]
        prob = {i: r[-1] for i, r in zip(sink, mat)}
        assert all(z > 0 for z in prob.values()) and sum(prob.values()) == 1
        for i in sink:
            assert 2*prob[i] == sum(z*steps[j].count(i) for j, z in prob.items())
        got.append(tuple(3*sum(z for j, z in prob.items() if pay[j] == label)
                         for label in (1, 2)))
    return tuple(got)


PATH = ("0000000000", "3000000000", "3300000000", "3300001000",
        "3330001000", "3330001002", "3330031002")


@cache
def pairs(w):
    modes = [set(components(w, s)) for s in (0, 1)]
    assert all(len(u) == 1 for u in modes)
    return tuple(F(a+b, 2) for a, b in zip(*(u.pop() for u in modes)))


def edits(w):
    for i, u in enumerate(w):
        for a in range(4 if i < 6 else 3):
            if u != a:
                yield w[:i]+(a,)+w[i+1:]


def payoff(sd, k):
    return sd[0]*F(1, 5)+sd[1]*F(16, 5*k)


def search():
    # Breadth first search. Exclude ambiguous long-run payoffs.
    from collections import deque
    start = (0,)*10
    queue = deque([(start, [start])])
    seen = {start}
    while queue:
        w, route = queue.popleft()
        if payoff(pairs(w), 2) == F(17, 15):
            return route
        for y in edits(w):
            if y in seen or any(len(set(components(y, s))) > 1 for s in (0, 1)):
                continue
            if payoff(pairs(y), 2) > payoff(pairs(w), 2):
                queue.append((y, route+[y]))
                seen.add(y)
    raise AssertionError("no strictly improving path")


def evolution():
    route = [tuple(map(int, s)) for s in PATH]
    assert route[-1] in predicted()
    assert all(y in edits(x) for x, y in zip(route, route[1:]))
    expect = [(36, 0), (8, 4), (0, 6), (3, 6), (2, 7), (5, 7), (4, 8)]
    assert [tuple(12*x for x in pairs(w)) for w in route] == expect
    for w in route:
        print("".join(map(str, w)), *pairs(w), payoff(pairs(w), 2), payoff(pairs(w), 3))
    for k in (2, 3):
        vals = [payoff(pairs(w), k) for w in route]
        changes = [payoff(pairs(y), k)-vals[0] for y in edits(route[0])]
        assert len(changes) == 26 and changes.count(0) == 24
        assert sum(a > 0 for a in changes) == (2 if k == 2 else 0)
        assert vals[-1] > vals[0] and all(x < y for x, y in zip(vals[1:], vals[2:]))
        assert (vals[1] > vals[0]) == (k == 2)
    assert len(search()) == 7
    from math import comb
    count = 0
    for k, j in product(range(1, 9), range(1, 11)):
        p = F(j, 11)
        for x, y in product(route, repeat=2):
            sx, dx = pairs(x)
            sy, dy = pairs(y)
            lhs = 0
            for i in range(k+1):
                v = F(i, k)
                shared = F(16, 5)*(v*dy+(1-v)*dx)
                lhs += (comb(k, i)*p**i*(1-p)**(k-i) *
                        (v*(sy/5+shared) - p*((v*sy+(1-v)*sx)/5+shared)))
            assert lhs == p*(1-p)*(payoff((sy, dy), k)-payoff((sx, dx), k))
            count += 1
    print(count, "exact founder comparisons")


def finite_check():
    for n, j in product(range(6, 81), range(1, 20)):
        z = 2**n
        p, q = F(z, 2*z-1), F(1, 2*z-1)
        a, b = 1-F(j, 20), 4-F(j, 20)
        price = (b*p-2*a)/(1+p)
        assert price > 0 and b*q-2*a-(1-q)*price < 0
        assert 3*a+2*price == (2*z*b+(z+1)*a)/(3*z-1)
    print(75*19, "finite fixed-direction checks")



def certificate(w, fav):
    # Solve 2 V - 2 P V = 2*(36*reward - 12*rate) on the full 10 states.
    rate, = set(components(w, fav))
    rows = []
    for i in range(10):
        v, s = divmod(i, 2)
        j = successors(w, v, s)
        dest = [2*j, 2*j+1] if s == fav else [2*j+fav]*2
        single, double = v < 3 and j < 3, v == 3+s
        rows.append([F(2*(k==i)-dest.count(k)) for k in range(10)]+
                    [72*single-24*rate[0], 72*double-24*rate[1]])
    pivot = []
    for j in range(10):
        i = len(pivot)
        q = next((k for k in range(i, 10) if rows[k][j]), None)
        if q is None:
            continue
        pivot.append(j)
        rows[i], rows[q] = rows[q], rows[i]
        rows[i] = [x/rows[i][j] for x in rows[i]]
        for k in range(10):
            if k != i:
                rows[k] = [x-rows[k][j]*y for x, y in zip(rows[k], rows[i])]
    vv = [12*x for x in rate]
    for u in (-2,-1):
        vv.extend(rows[pivot.index(i)][u] if i in pivot else F(0) for i in range(10))
    assert all(F(x).denominator == 1 for x in vv)
    return list(map(int, vv))


def compare_lean():
    from pathlib import Path
    from ast import literal_eval
    path = Path(__file__).with_name("KitWheel.lean")
    rows = literal_eval(path.read_text().split("def path : List Row := ", 1)[1].split("\ndef checkStep", 1)[0])
    for code, (word, left, right) in zip(PATH, rows, strict=True):
        w = tuple(map(int, code))
        assert list(w) == word
        assert certificate(w, 0) == left and certificate(w, 1) == right
    print("14 exact certificates match the Lean tables")


if __name__ == "__main__":
    compare_lean()
    finite_check()
    evolution()
    enumerate_rules()
