"""Exact enumeration for KIT_SEAL.md. Standard library, no sampling."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb, factorial

K = 3
A = 2**K
V = range(K+1)


def moves(p, x, willing):
    n = len(p)
    c = [int(i < 2)-x[i] for i in range(n)]
    for i, j in enumerate(p):
        c[j] += x[i]
    assert min(c) >= 0 and sum(c) == 2
    for i, j in enumerate(p):
        for d, available in [(1, c[i]), (-1, c[j])]:
            if available and 0 <= x[i]+d <= K:
                yield p, x[:i]+(x[i]+d,)+x[i+1:]
    for i, j in combinations(range(n), 2):
        if x[i] == x[j] and (x[i] == 0 or (x[i] == K and {i, j} <= willing)):
            t = list(p)
            t[i], t[j] = t[j], t[i]
            yield tuple(t), x


def directly(n, willing):
    """Ignore tag names for reachability and weight each tuple by tag multiplicity."""
    start = (tuple(range(n)), (0,)*n)
    seen, todo = {start}, [start]
    counts, snapshots = Counter(), Counter()
    while todo:
        p, x = todo.pop()
        for state in moves(p, x, willing):
            if state not in seen:
                seen.add(state)
                todo.append(state)
        unseen = set(range(n))
        full, empty = set(), set()
        loops = 0
        while unseen:
            cycle = set()
            i = min(unseen)
            while i in unseen:
                unseen.remove(i)
                cycle.add(i)
                i = p[i]
            if min(cycle) < 2:
                loops += 1
            elif x[i] == 0:
                empty.update(cycle)
            else:
                assert x[i] == K and cycle & willing
                full.update(cycle)
        assert not full or willing-full
        snapshots[x] += 2**sum(x)
        counts[loops, len(full), len(empty), len((empty | full) & willing)] += 2**sum(x)
    return counts, len(seen), snapshots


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


def full_choices(n, w, m):
    # Each full SITE has A label strings. A full cycle needs a willing outlet.
    # w willing nonseeds, m willing overall. Distinguished full circuits
    # must each contain a willing site, with one more outside their union.
    yield 0, 0, 1
    for i in range(1, min(w, m-1)+1):
        for b in range(n-2-w+1):
            count = (comb(w, i)*comb(n-2-w, b)*factorial(i)*factorial(b)
                     * A**(i+b)*comb(i+b-1, b))
            yield i+b, i, count


def formula(n, w, m):
    out = Counter()
    for h, i, count in full_choices(n, w, m):
        r = n-2-h
        for e in range(r+1):
            for j in range(max(0, e-(r-w+i)), min(w-i, e)+1):
                mult = count*comb(w-i, j)*comb(r-w+i, e-j)*factorial(e)*factorial(r-e)
                for loops, size in enumerate(seeded(r-e), 1):
                    out[loops, h, e, i+j] += mult*size
    return out


@lru_cache(None)
def rest(r):
    sizes = [sum(seeded(r-e)) for e in range(r+1)]
    return sum(sizes), sum(e*s for e, s in enumerate(sizes))


def fixed(n, w, m):
    """Spanning probability and expected frozen counts by type."""
    total = dead = willing_dead = 0
    for h, i, count in full_choices(n, w, m):
        r = n-2-h
        z, ez = rest(r)
        mult = count*factorial(r)
        total += mult*z
        dead += mult*(h*z+ez)
        willing_dead += mult*i*z
        if r:
            assert mult % r == 0
            willing_dead += mult//r*(w-i)*ez
    return (F(factorial(n-2)*seeded(n-2)[0], total),
            F(willing_dead, total), F(dead-willing_dead, total))


def cohort(n, m):
    weighted = [(F(comb(m, a)*comb(n-m, 2-a), comb(n, 2)), fixed(n, m-a, m))
                for a in range(max(0, 2-(n-m)), min(2, m)+1)]
    assert sum(q for q, _ in weighted) == 1
    return tuple(sum(q*v[i] for q, v in weighted) for i in range(3))


def test():
    cases = states = 0
    for n in range(2, 6):
        records = {}
        for w in range(n-1):
            for a in range(3):
                willing = set(range(a)) | set(range(2, 2+w))
                obs, size, snapshots = directly(n, willing)
                if len(willing) in (0, n):
                    records[len(willing)] = snapshots
                pred = formula(n, w, w+a)
                assert obs == pred, (n, w, a, obs-pred, pred-obs)
                z = sum(obs.values())
                assert fixed(n, w, w+a) == (
                    F(obs[1, 0, 0, 0], z),
                    F(sum(k*v for (_, _, _, k), v in obs.items()), z),
                    F(sum((h+e-k)*v for (_, h, e, k), v in obs.items()), z))
                cases += 1
                states += size
        u, v = records[0], records[n]
        s, t = sum(u.values()), sum(v.values())
        tv = F(sum(abs(u[k]*t-v[k]*s) for k in u.keys() | v.keys()), 2*s*t)
        assert tv <= visible_bound(n)
        print("Exact height TV and coupling bound:", n, float(tv), float(visible_bound(n)))
    print("Exact graph comparisons and reachable tuples:", cases, states)


def visible_bound(n):
    # Common submeasure indexed by empty count and total length of the
    # two one-deficit tails. Normalize by (n-2)! on both sides.
    N = n-2
    z0 = rest(N)[0]
    z1 = sum(A**h*rest(N-h)[0] for h in range(N+1))
    overlap = 0
    for e in range(N+1):
        for j in range(N-e+1):
            t = N-e-j
            common = 2*(j+1)*2**(K*(n-e)-j)
            overlap += common*min((t+1)*z1, comb(t+2, 2)*z0)
    assert 0 <= overlap <= z0*z1
    return 1-F(overlap, z0*z1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    test()
    print("n, span restrictive, span permissive, dead fraction permissive,",
          "dead fraction two permissive, TV upper, mixed edge, clonal edge, crossing")
    for n in (4, 8, 16, 32, 64, 128, 256):
        p0, _, c = cohort(n, 0)
        p1, o, _ = cohort(n, n)
        _, x, y = cohort(n, n//2)
        assert cohort(n, 1)[0] == p0
        _, z, d = cohort(n, 2)
        mixed, clonal = 2*(x-y)/n-F(1, 6), (o-c)/n-F(1, 6)
        bound = visible_bound(n)
        if mixed < 0 < clonal:
            crossing = -mixed/(clonal-mixed)
            assert mixed*(1-crossing)+clonal*crossing == 0
            last = f"{float(crossing):.8f}"
        else:
            last = "none"
        if n == 256:
            assert bound < F(13, 1000) and p0-p1 > F(43, 100)
            assert F(48, 100) < crossing < F(51, 100)
        print(n, *(f"{float(a):.8f}" for a in
                   (p0, p1, o/n, (z+d)/n, bound, mixed, clonal)), last)
