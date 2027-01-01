"""RayDetour. Exhaustive signed-connection controls and finite-lineage arithmetic."""
from collections import deque
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import permutations, product


def viable(p):
    return len({(v > 0, i+v) for i, v in enumerate(p, 1)}) == len(p)


def moves(p, signed=True):
    for i, v in enumerate(p):
        if signed:
            yield p[:i]+(-v,)+p[i+1:]
        for j in range(i):
            yield p[:j]+(v,)+p[j+1:i]+(p[j],)+p[i+1:]


def bands(k):
    # Integer numerators, common denominator D.
    D = 400*(k-1)**2
    a = [3*D+400*(k-1)*i for i in range(k)]
    b = [D+(400*(k-1)-1)*i for i in range(k)]
    return a, b, D


def rates(p, a, b):
    return [t+(b[v-1] if v > 0 else -b[-v-1]) for t, v in zip(a, p)]


def win(p):
    a, b, _ = bands(len(p))
    return Q(sum(r*r for r in rates(p, a, b)), 2*sum(t*t for t in a+b))


def breadth(start, signed=True):
    q, dist = deque([start]), {start: 0}
    while q:
        p = q.popleft()
        for v in moves(p, signed):
            if v not in dist and viable(v):
                dist[v] = dist[p]+1
                q.append(v)
    return dist


def census(k):
    start = tuple(range(1, k+1))
    a, b, D = bands(k)
    T = 9*(k-1)
    assert len(breadth(start, False)) == 1
    total = ok = pos = 0
    for p in permutations(start):
        for s in product([1, -1], repeat=k):
            v = tuple(x*y for x, y in zip(p, s))
            r = sorted(rates(v, a, b))
            gap = min(y-x for x, y in zip(r, r[1:]))
            # Check physical gap margins independently from the integer code test.
            if viable(v):
                assert gap*T >= 8*D
                ok += 1
                pos += int(min(v) > 0)
            else:
                assert 100*gap*T <= 9*D
            assert gap >= 1  # Long packet of duration 8D suffices.
            total += 1
    reach = breadth(start)
    print(k, total, pos, ok, len(reach), max(reach.values()))
    assert len(reach) == ok
    if k >= 3:
        assert reach[(2, 3, 1)+start[3:]] == 4


def shortest(k):
    # Two flips and two swaps are necessary. Both swaps must stay in the
    # three moved columns, and the sole negative must break their final tie.
    end = tuple(range(1, k+1))
    start = (2, 3, 1)+end[3:]
    def paths(p, left):
        if not left:
            if p == end:
                yield (p,)
            return
        for front in moves(p[:3]):
            nxt = front+end[3:]
            if viable(nxt):
                for seq in paths(nxt, left-1):
                    yield (p,)+seq
    chains = list(paths(start, 4))
    assert len(chains) == 4
    if k == 4:
        for path in chains:
            print("route", path)
    assert all(win(p[-2]) < win(start) < win(end) for p in chains)
    # A long packet resolves all three possible intermediate transpositions.
    mid = set(moves(start, False)) & set(moves(end, False))
    assert len(mid) == 3 and not any(map(viable, mid))
    mu = Q(1, 100)
    L = k*(k+1)//2
    short = (mu/L)**4*sum(prod_q(win(q) for q in path[:-1]) for path in chains)
    long = (mu/L)**2*win(start)*sum(win(q) for q in mid)
    double = 3*win(start)*(mu/L)**2
    assert double/short >= Q(3, 4)*(L/mu)**2
    assert len(set(moves(start)) & set(moves(end))) == 3
    if k == 4:
        # Independent forward propagation, including unchanged and blocked offspring.
        mass = {start: Q(1)}
        for t in range(1, 5):
            nxt = {}
            for p, prob in mass.items():
                if not viable(p):
                    continue
                paid = prob*win(p)
                nxt[p] = nxt.get(p, Q(0)) + (1-mu)*paid
                for v in moves(p):
                    nxt[v] = nxt.get(v, Q(0)) + (mu/L)*paid
            mass = nxt
            assert mass.get(end, Q(0)) == (short if t == 4 else 0)
    budgeted = long*((1-mu)*win(end))**2
    assert budgeted > short
    print("k, strict, long, two internal moves, four-slot subset, lower ratio, starts for 50%")
    with localcontext() as ctx:
        ctx.prec = 60
        p = Decimal(short.numerator)/Decimal(short.denominator)
        count = (Decimal("0.5").ln()/(1-p).ln()).to_integral_value(rounding="ROUND_CEILING")
        print(k, float(short), float(long), float(double), float(budgeted), float(budgeted/short), count)


def prod_q(xs):
    p = Q(1)
    for x in xs:
        p *= x
    return p


if __name__ == "__main__":
    print("k, total, viable positive, viable signed, reachable signed, max distance")
    for n in range(2, 8):
        census(n)
    for n in (4, 16):
        shortest(n)
