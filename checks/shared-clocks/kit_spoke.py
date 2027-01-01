"""Local inversion, invariant weights and work comparisons for KIT_SPOKE.md.
Run with Python 3.10+ and assertions enabled. No random sampling or libraries.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("enable assertions")

OPEN = ("empty", None, 0)


def labels(size):
    yield OPEN
    for g in (0, 1):
        yield ("held", g, None)
        for j in range(size):
            yield ("empty", g, j)
            yield ("held", g, j)


def step(size, q, s):
    flag, g, j = q
    if q == OPEN:
        return ("held", s, None), "store"
    if flag == "empty":
        if g == s:
            return ("held", g, j), "store"
        return (OPEN if j == size-1 else ("empty", g, j+1)), "single"
    if g == s:
        return ("empty", g, ((j or 0)+1) % size), "double"
    return (OPEN if j is None else ("empty", g, j)), "cancel"


def neutral(q):
    return q == OPEN or q[2] is None


def compatible(q, last_single):
    return neutral(q) == (last_single and (q[2] or 0) == 0)


def histories(n):
    incoming = defaultdict(list)
    with_history = {}
    checks = 0
    for q in labels(n):
        for s in (0, 1):
            nxt, act = step(n, q, s)
            desc = (s, act, nxt)
            incoming[desc].append(q)
            paid = act in ("single", "double")
            assert (nxt[2] or 0) == ((q[2] or 0)+int(paid)) % n
            for previous in (False, True):
                if not compatible(q, previous):
                    continue
                flag = (act == "single") if paid else previous
                assert compatible(nxt, flag)
                assert (previous, desc) not in with_history
                with_history[previous, desc] = q
                checks += 1

    collisions = {key: set(v) for key, v in incoming.items() if len(v) != 1}
    assert collisions == {
        (s, "double", ("empty", s, 1 % n)):
        {("held", s, 0), ("held", s, None)} for s in (0, 1)}
    return checks, collisions


def reach(starts, edges):
    seen = set(starts)
    todo = list(seen)
    while todo:
        for y in edges[todo.pop()]:
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


def law(n, f, collisions):
    # For the ideal stream, check one closed class, all starting states,
    # and the full invariant mass by direct one-step transfer.
    b = 1-f
    weights = Counter()
    for j in range(n):
        weights[("empty", f, j), f] = 4 if j else 2
        weights[("empty", f, j), b] = 1
        for s in (f, b):
            weights[("held", f, j), s] = 2 if j else 1
    weights[OPEN, f] = 2
    for s in (f, b):
        weights[("held", f, None), s] = 1
    assert sum(weights.values()) == 9*n
    edges, reverse = {}, defaultdict(set)
    mass, tags, acts = Counter(), Counter(), Counter()
    for q in labels(n):
        for s in (0, 1):
            nxt, a = step(n, q, s)
            x = q, s
            successors = [(nxt, f), (nxt, b if s == f else f)]
            edges[x] = successors
            for y in successors:
                reverse[y].add(x)
                mass[y] += weights[x]
            if weights[x]:
                if q[0] == "empty":
                    assert (a == "store") == (s == f)
                acts[a] += weights[x]
                if (s, a, nxt) in collisions:
                    tags[neutral(q)] += weights[x]
    assert len(edges) == 2*(4*n+3)
    assert mass == Counter({i: 2*v for i, v in weights.items()})
    assert reach([(OPEN, f)], edges) == set(weights)
    assert reach([(OPEN, f)], reverse) == set(edges)
    assert acts == Counter(store=4*n, single=n, cancel=2*n, double=2*n)
    assert tags == Counter({False: 1, True: 1})

    # Waiting for the first correct double. Rows are indexed by the
    # previous sign, before drawing another kick. Include every wrong label.
    def delay(x, prev):
        if x == OPEN:
            return 6 if prev == f else 4
        if x[0] == "empty" and x[1] == b:
            return 3*(n-x[2])+6 - (2 if prev == b else 0)
        raise AssertionError(x)

    for q in [OPEN]+[("empty", b, j) for j in range(n)]:
        for prev in (f, b):
            expect = Q()
            for s in (f, b if prev == f else f):
                nxt, a = step(n, q, s)
                if a == "single":
                    expect += Q(1+delay(nxt, s), 2)
                else:
                    assert a == "store"
                    for t in (f, b if s == f else f):
                        out, a2 = step(n, nxt, t)
                        if a2 == "double":
                            assert t == f
                            expect += Q(2, 4)
                        else:
                            assert a2 == "cancel"
                            expect += Q(2+delay(out, t), 4)
            assert expect == delay(q, prev)
    assert (delay(("empty", b, 0), f)-6)*Q(sum(tags.values()), 3*n) == 2
    return len(edges)


def witness():
    for size, stage, word, expected in [
            (1, 0, "011001", ("--S-DS", "S-DS--")),
            (4, 1, "00001", ("-D-DS", "SSS--"))]:
        for start in (0, 1):
            x = ("empty", start, stage)
            log = ""
            for s in map(int, word):
                x, a = step(size, x, s)
                log += {"single": "S", "double": "D"}.get(a, "-")
            assert log == expected[start] and x == OPEN
        assert expected[0].count("-") == expected[1].count("-")
        if size == 1:
            assert {v.replace("-", "") for v in expected} == {"SDS"}
        print("same end state and release count", size, word, *expected)


def competition():
    a, d, service = Q(1, 5), Q(16, 5), Q(1, 64)
    def net(l, tag):
        return d - service*(4*l+3) - tag/Q(l)
    # Every individual double can pay even when a tag is needed.
    feasible = lambda l, fee: (4*l+3)*service+fee <= d
    best = {}
    for fee in (0, 1):
        opts = []
        for n in range(1, 65):
            if feasible(n, fee):
                opts.append((net(n, fee), n))
            if fee:
                assert (d-net(n, 1)-Q(35, 64))*(16*n) == (n-4)**2
        assert not feasible(65, fee)
        best[fee] = max(opts)
        assert sum(w == best[fee][0] for w, _ in opts) == 1
    assert best == {0: (d-Q(7, 64), 1), 1: (d-Q(35, 64), 4)}
    for f in (1, 2, 3, 4, 5, 6):
        baseline = max(3*a, d/(2*f))
        score = a/3+2*net(4, 1)/(3*f)
        assert (score > baseline) == (f in (1, 2, 3))
        if f == 2:
            assert a/3+net(1, 1)/3 < (d-3*service)/4 < baseline < score
        print("founders, static bound, paid four-stage score", f, baseline, score)
    # Compare directly to a population that immediately unloads everything.
    # No service charged to the resident. Mutant pays its full bill.
    from math import comb
    cases = 0
    for f in range(1, 9):
        for k in range(1, 12):
            p = Q(k, 12)
            for s0, d0 in ((Q(3), Q()), (Q(), d/2)):
                lhs = Q()
                for m in range(f+1):
                    x = Q(m, f)
                    share = x*Q(2, 3)*net(4, 1)+(1-x)*d0
                    mutant, resident = a/3+share, s0*a+share
                    lhs += comb(f, m)*p**m*(1-p)**(f-m)*(
                        x*mutant - p*(x*mutant+(1-x)*resident))
                rhs = p*(1-p)*(a/3-s0*a+(Q(2, 3)*net(4, 1)-d0)/f)
                assert lhs == rhs
                cases += 1
    print(cases, "exact comparisons with both extreme residents")


if __name__ == "__main__":
    local = states = 0
    sizes = list(range(1, 65))+[96, 128, 256, 512]
    for n in sizes:
        checked, collisions = histories(n)
        local += checked
        states += sum(law(n, fav, collisions) for fav in (0, 1))
    print(len(sizes), "sizes,", local, "compatible updates,", states, "crossing states")
    witness()
    competition()
