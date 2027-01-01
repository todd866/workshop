"""Exact checks for the two-carrier circuit model. Run python3 kit_splice.py."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial, prod


def moves(q, x, cap):
    s = len(q)
    c = [q[i] + x[i-1] - x[i] for i in range(s)]
    assert min(c) >= 0 and sum(c) == sum(q)
    for i in range(s):
        for sign, available in [(1, c[i]), (-1, c[(i+1) % s])]:
            if available and 0 <= x[i]+sign <= cap:
                yield i, sign, x[:i]+(x[i]+sign,)+x[i+1:]


def states(q, cap):
    empty = (0,)*len(q)
    seen, todo = {empty}, [empty]
    while todo:
        x = todo.pop()
        for i, sign, y in moves(q, x, cap):
            assert (i, -sign, x) in moves(q, y, cap)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    if not sum(q):
        assert seen == {empty}
    else:
        feasible = {x for x in product(range(cap+1), repeat=len(q))
                    if all(x[i] <= x[i-1]+v for i, v in enumerate(q))}
        assert feasible == seen
    assert all(max(x)-min(x) <= sum(q) for x in seen)
    return seen


def phases():
    q, cap, bases = (2, 0), 3, (3, 4)
    edges = {}
    for x in states(q, cap):
        for a in product(*map(range, bases)):
            def shift(i, d):
                return a[:i]+((a[i]+d) % bases[i],)+a[i+1:]
            for i, d in product(range(2), (-1, 1)):
                edges[x, a, x, shift(i, d)] = i+1
            for i, d, y in moves(q, x, cap):
                b = shift(i, d)
                edges[x, a, y, b] = 1+(a if d == 1 else b)[i]+i
    assert all(edges[y, b, x, a] == r for (x, a, y, b), r in edges.items())
    return len(edges)


def placements(cap=3):
    count = 0
    for s in range(1, 7):
        for m in range(3):
            total = [F(0)]*s
            for pos in product(range(s), repeat=m):
                q = tuple(pos.count(i) for i in range(s))
                xs = states(q, cap)
                count += 1
                for i in range(s):
                    total[i] += F(sum(x[i] for x in xs), len(xs))
            assert total == [F(cap*s**m if m else 0, 2)]*s
        full = states((1,)*s, cap)
        assert all(2*sum(x[i] for x in full) == cap*len(full) for i in range(s))
    return count


def loops(p):
    labels = [None]*len(p)
    for i in range(len(p)):
        if labels[i] is None:
            j = i
            while labels[j] is None:
                labels[j] = i
                j = p[j]
            assert j == i
    sizes = Counter(labels)
    return labels, [sizes[j] for j in labels]


def swaps():
    count = 0
    for n in range(2, 8):
        u = [n*n-(n-s)**2 for s in range(n+1)]
        for p in permutations(range(n)):
            labels, old = loops(p)
            for i, j in combinations(range(n), 2):
                r = list(p)
                r[i], r[j] = r[j], r[i]
                _, new = loops(r)
                a, b = old[i], old[j]
                g = [u[y]-u[x] for x, y in zip(old, new)]
                cross = labels[i] != labels[j]
                if cross:
                    assert new[i] == new[j] == a+b
                    assert min(g[i], g[j]) >= 1
                    assert (min(g[i], g[j]) > 2) == (a+b < n or min(a, b) >= 2)
                    assert sum(g) == a*b*(4*n-3*(a+b))
                else:
                    assert new[i]+new[j] == a and max(g[i], g[j]) < 0
                if n >= 4:
                    assert (g[i]+g[j] > 4) == cross
                count += 1
    return count


@lru_cache(None)
def success(sizes):
    if len(sizes) == 1:
        return F(1)
    if len(sizes) == 2:
        return F(min(sizes) >= 2)
    den = 0
    num = F(0)
    for i, j in combinations(range(len(sizes)), 2):
        a, b = sizes[i], sizes[j]
        rest = sizes[:i]+sizes[i+1:j]+sizes[j+1:]+(a+b,)
        den += a*b
        num += a*b*success(tuple(sorted(rest)))
    return num/den


def all_orders(n=4):
    wins = 0
    pairs = list(combinations(range(n), 2))
    for order in permutations(pairs):
        p = list(range(n))
        for i, j in order:
            _, old = loops(p)
            p[i], p[j] = p[j], p[i]
            _, new = loops(p)
            if min((n-old[k])**2-(n-new[k])**2 for k in (i, j)) <= 2:
                p[i], p[j] = p[j], p[i]
        wins += loops(p)[1][0] == n
    assert F(wins, factorial(len(pairs))) == success((1,)*n)
    return wins


def parts(n, lower=1):
    if not n:
        yield ()
    for a in range(lower, n+1):
        for rest in parts(n-a, a):
            yield (a,)+rest


def copying(n, t):
    size = total = 0
    for sizes in parts(n):
        mult = factorial(n)//prod(a**b*factorial(b) for a, b in Counter(sizes).items())
        loss = sum(s*(n-s)**2 for s in sizes)
        k = n-max(sizes)
        if 2*k < n:
            assert abs(loss-k*n*n) <= k*k*n and 4*loss >= k*n*n
        else:
            assert 4*loss >= n**3
        size += mult
        total += mult*(n**3-loss)**t
    assert size == factorial(n)
    return F(factorial(n-1)*(n**3)**t, total)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("placements, directed phase moves, outlet swaps:", placements(), phases(), swaps())
    print("four-site successes among 720 orders:", all_orders())
    print("sites | fee-two completion | one loop after n copying rounds")
    for n in (4, 8, 16, 32):
        assert copying(n, 0) == F(1, n)
        print(n, f"{float(success((1,)*n)):.9f}", f"{float(copying(n, n)):.9f}")
