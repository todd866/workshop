"""Reproduce the three-packet word-gate contest. Standard library only."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial, prod

K = 3
V = range(K+1)


@lru_cache(None)
def segment(a):
    # Actual stack heights. Seed at the first vertex, ordinary vertices after.
    if a == 1:
        return [[2**j if j <= i+1 else 0 for j in V] for i in V]
    s = segment(a-1)
    return [[2**j*sum(s[i][j:]) for j in V] for i in V]


@lru_cache(None)
def seeded(l):
    # Divide by l!, for l ordinary vertices on the two seeded segments.
    one = two = 0
    for a in range(1, l+2):
        u, v = segment(a), segment(l+2-a)
        one += sum(u[i][j]*v[j][i] for i in V for j in V)
        two += sum(u[i][i] for i in V)*sum(v[i][i] for i in V)
    return one, two


ALL = (1, 2, 4, 8)
CAP = (1, 2, 4, 0)
FEE = F(1, 48)
R = F(3, 4)
assert K == 3


def fee(a):
    return (15-sum(a))*FEE


@lru_cache(None)
def poly(a, N):
    """Detached counts divided by h!, using a geometric tail per height."""
    f = [1]+[0]*N
    for count, words in zip(a, ALL):
        tail, prev = 0, f[0]
        for j in range(1, N+1):
            tail = words*tail + count*prev
            prev = f[j]
            f[j] += tail
    return tuple(f)


@lru_cache(None)
def totals(a, n):
    assert a[0]
    N = n-2
    terms = [ways*sum(seeded(N-h)) for h, ways in enumerate(poly(a, N))]
    return sum(terms), sum(h*t for h, t in enumerate(terms))


def live(a, n):
    if not a[0]:
        return F(2, n)
    z, d = totals(a, n)
    return 1-F(d, n*z)


def span(a, n):
    return F(seeded(n-2)[0], totals(a, n)[0]) if a[0] else F(0)


def focal(a, resident, n):
    """One nonseed mutant among n-1 residents. Probability it stays live."""
    assert a[0] and resident in (CAP, ALL)
    z, d = totals(resident, n)
    correction = F(0)
    for j in range(1, 4):
        if resident[j] and a[j] != resident[j]:
            exclude = resident[:j]+(0,)+resident[j+1:]
            correction += (1-F(a[j], ALL[j]))*(z-totals(exclude, n)[0])
    return F((n-2)*z-d)/((n-2)*z-correction)


def mixed(a, resident, n):
    # For gates rejecting the empty word, use an upper bound throughout.
    if not a[0]:
        return F(2, n)
    return F(2, n)+F(n-2, n)*focal(a, resident, n)


def invasion(a, resident, n):
    return R*live(a, n)+(1-R)*mixed(a, resident, n)-fee(a)-live(resident, n)+fee(resident)


def neighbours(a):
    for j, count in enumerate(a):
        for v in (count-1, count+1):
            if 0 <= v <= ALL[j]:
                yield a[:j]+(v,)+a[j+1:]


def direct(gates):
    """Enumerate labelled stacks. Encode a binary word w as the binary numeral 1w."""
    n = len(gates)
    start = tuple(range(n)), (1,)*n
    todo, seen = [start], {start}
    dead = [0]*n
    spanning = 0
    while todo:
        p, stacks = todo.pop()
        x = [s.bit_length()-1 for s in stacks]
        c = [int(i < 2)-x[i] for i in range(n)]
        for i, j in enumerate(p):
            c[j] += x[i]
        assert min(c) >= 0 and sum(c) == 2
        reached = {0, 1}
        for _ in range(n):
            reached |= {p[i] for i in reached}
        for i in range(n):
            dead[i] += i not in reached
        i = p[0]
        length = 1
        while i:
            i = p[i]
            length += 1
        spanning += length == n

        def visit(y):
            if y not in seen:
                seen.add(y)
                todo.append(y)

        for i, j in enumerate(p):
            if x[i] < K and c[i]:
                for bit in (0, 1):
                    visit((p, stacks[:i]+(2*stacks[i]+bit,)+stacks[i+1:]))
            if x[i] and c[j]:
                visit((p, stacks[:i]+(stacks[i]//2,)+stacks[i+1:]))
        for i, j in combinations(range(n), 2):
            if x[i] == x[j] and stacks[i] in gates[i] and stacks[j] in gates[j]:
                s = list(p)
                s[i], s[j] = p[j], p[i]
                visit((tuple(s), stacks))
    return len(seen), dead, spanning


def profile(gate):
    return tuple(sum(s.bit_length() == d+1 for s in gate) for d in range(4))


def small():
    n = 3
    count = 0
    for g in (set(range(1, 16)), set(range(1, 8)), {1}, {1, 3, 4, 9},
              {1, 2, 6, 14}, {1, 2, 3, 4, 5, 6, 7, 8}, {2, 3, 4, 14}):
        a = profile(g)
        z, d, s = direct((g,)*n)
        assert 1-F(sum(d), n*z) == live(a, n)
        assert F(s, z) == span(a, n)
        count += z
        if a[0]:
            assert z == factorial(n-2)*totals(a, n)[0]
            for r in (set(range(1, 16)), set(range(1, 8))):
                z, d, s = direct((r, r, g))
                assert 1-F(d[-1], z) == focal(a, profile(r), n)
                count += z
    # Two detached nonseeds can now lie on the same circuit. Check a
    # partially permissive profile via the full stack transition graph.
    g = {1, 2, 5, 6, 10}
    z, d, s = direct((g,)*4)
    count += z
    a = profile(g)
    assert z == 2*totals(a, 4)[0]
    assert 1-F(sum(d), 4*z) == live(a, 4) and F(s, z) == span(a, 4)
    return count


def recode(bits):
    # Refusal bits, in increasing order of word length. Each block's
    # first bit sets the default for its own height, including height 0.
    for width in ALL:
        start = width-1
        if (bits >> start) & 1:
            bits ^= ((1 << width)-2) << start
    return bits


def mutation(scores, mu, expected):
    histogram = [[0]*16 for _ in range(2)]
    for bits in range(2**15):
        other = recode(bits)
        assert recode(other) == bits
        a = tuple(w-((bits >> (w-1)) & ((1 << w)-1)).bit_count() for w in ALL)
        if scores[a] > 0:
            histogram[0][bits.bit_count()] += 1
            histogram[1][other.bit_count()] += 1
    def mass(row):
        return sum(k*mu**j*(1-mu)**(15-j) for j, k in enumerate(row))
    assert sum(histogram[0]) == sum(histogram[1]) == 43
    p, q = map(mass, histogram)
    assert p == expected and q > 80000000000000*p
    assert histogram[1][1] == 1
    print("winning distances", histogram)
    print("baseline and exceptions, ratio", float(q), float(q/p))


def contest(n):
    profiles = list(product(*(range(x+1) for x in ALL)))
    multiplicity = {a: prod(comb(w, k) for w, k in zip(ALL, a)) for a in profiles}
    assert len(profiles) == 270 and sum(multiplicity.values()) == 2**15
    fitness = {a: live(a, n)-fee(a) for a in profiles}
    assert max(fitness, key=fitness.get) == CAP
    gap = min(fitness[CAP]-v for a, v in fitness.items() if a != CAP)
    assert gap > 0
    print("n, profiles, tables:", n, len(profiles), sum(multiplicity.values()))
    print("clonal best margin", float(gap))
    for resident in (ALL, CAP):
        scores = {a: invasion(a, resident, n) for a in profiles}
        assert scores[resident] == 0
        runner = max((s, a) for a, s in scores.items() if a != resident)
        single = max((scores[a], a) for a in neighbours(resident))
        invading = sum(multiplicity[a] for a in profiles if scores[a] > 0)
        assert single[0] < 0
        assert all(scores[a] < 0 for a in profiles if not a[0])
        print("resident", resident, "live", float(live(resident, n)), "span", float(span(resident, n)))
        print("invaders", invading, "best", runner[1], float(runner[0]),
              "best single", single[1], float(single[0]))
        for f in (F(1,64), F(1,40)):
            # Affine in the fee. Strict signs here hold throughout the interval.
            adjusted = {a: v+(FEE-f)*(sum(resident)-sum(a))
                        for a, v in scores.items()}
            if resident == ALL:
                assert adjusted[CAP] > 0
                assert all(adjusted[a] < 0 for a in profiles if a != ALL and a[-1])
            else:
                assert max(v for a, v in adjusted.items() if a != CAP) < 0
        if resident == ALL:
            assert runner[1] == CAP and runner[0] > 0
            assert all(scores[a] < 0 for a in profiles if a != ALL and a[-1])
            min_edits = min(15-sum(a) for a, v in scores.items() if v > 0)
            assert min_edits == 8
            ways = [sum(multiplicity[a] for a, v in scores.items()
                        if v > 0 and 15-sum(a) == j+8) for j in range(8)]
            assert sum(ways) == 43 and ways[0] == 1
            print("minimum edits and successful counts by extra edits", min_edits, ways)
            mu = F(1, 100)
            prob = sum(k*mu**(8+i)*(1-mu)**(7-i) for i, k in enumerate(ways))
            assert 0 < prob <= mu**8
            print("successful rare mutant probability at 1 percent", float(prob))
            mutation(scores, mu, prob)
            print("successive full vetoes vs ALL", [round(float(scores[1,2,4,i]), 7)
                                                     for i in range(8, -1, -1)])
        else:
            assert runner[0] < 0


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def group(n, m):
    """Expected counts of sites unable to work in each class, m permissive."""
    N = n-2
    z0, d0 = totals(CAP, n)
    out = [F(0), F(0)]
    for a in range(3):
        w = m-a
        if not 0 <= w <= N:
            continue
        prob = F(comb(m, a)*comb(n-m, 2-a), comb(n, 2))
        z, dead, perm = factorial(N)*z0, factorial(N)*d0, factorial(N-1)*w*d0
        for h in range(1, N+1):
            # Sum i and i^2 over h-subsets. Remove subsets violating the
            # outside requirement when no permissive seed is available.
            bad = choose(N-w, h-w) if a == 0 else 0
            first = w*choose(N-1, h-1)-w*bad
            if not first:
                continue
            second = first+w*(w-1)*(choose(N-2, h-2)-bad)
            left = N-h
            zs, ds = totals(CAP, left+2)
            f = factorial(h-1)*ALL[-1]**h*factorial(left)
            z += f*first*zs
            dead += f*first*(h*zs+ds)
            perm += f*second*zs
            if left:
                perm += (f//left)*(w*first-second)*ds
        out[0] += prob*F(perm, z)
        out[1] += prob*F(dead-perm, z)
    return out


def sweep(n):
    risks = [group(n, m) for m in range(n+1)]
    assert risks[0][1] == n*(1-live(CAP, n))
    assert risks[n][0] == n*(1-live(ALL, n))
    assert risks[1][0] == 1-mixed(ALL, CAP, n)
    assert risks[n-1][1] == 1-mixed(CAP, ALL, n)
    edges = []
    for m in range(n):
        c = 1-risks[m][1]/(n-m)
        o = 1-risks[m+1][0]/(m+1)
        edges.append(R*(live(CAP, n)-live(ALL, n))+(1-R)*(c-o)-fee(CAP))
    assert edges[-1] == invasion(CAP, ALL, n)
    assert edges[0] == -invasion(ALL, CAP, n)
    print("smallest edge, permissive companions", float(min(edges)), edges.index(min(edges)))
    assert min(edges) > F(79, 1000)
    assert min(edges)-8*(F(1, 40)-FEE) > 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("labelled reachable states across controls", small())
    contest(256)
    sweep(256)
