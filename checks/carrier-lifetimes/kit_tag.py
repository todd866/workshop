"""Exact stationary multilevel comparisons for capacity two, no empirical inputs."""
from fractions import Fraction as F
from math import comb, factorial
from kit_trap import moves


def averages(n):
    # Unlabelled state counts by the number of sites holding zero, one, two.
    # Sum over all starts and visit orders, then mark the focal site.
    def coefficients(a, b, c):
        # P=(1+z)^a (1+2z)^b (1+4z)^c. Clear the three factors
        # from P'/P to get a constant-space coefficient recurrence.
        total, u, v = a+b+c, a+2*b+4*c, 6*a+10*b+12*c
        x, y, z = 1, 0, 0
        yield x
        for i in range(total):
            num = (u-7*i)*x+(v-14*(i-1))*y+8*(total-i+2)*z
            val, rem = divmod(num, i+1)
            assert rem == 0 and val > 0
            x, y, z = val, x, y
            yield x

    mass = [[0]*n for _ in range(3)]
    for m in range(1, n+1):
        words = factorial(n)//factorial(n-m)
        shapes = [(n-m+1, m-1, 0)]+[(n-m, m-i, i) for i in range(m+1)]
        for shape in shapes:
            for j, count in enumerate(shape):
                if not count:
                    continue
                others = list(shape)
                others[j] -= 1
                for d, w in enumerate(coefficients(*others)):
                    mass[j][d] += words*count*w
    return [(F(b+2*c, a+b+c), F(2*b+8*c, a+2*b+4*c)) for a, b, c in zip(*mass)]


def direct(n, roam):
    components = []
    for start in range(1 if roam else n):
        seen = set()
        queue = [(start, (-1,)*n, ((),)*n, (0,)*n)]
        while queue:
            s = queue.pop()
            if s in seen:
                continue
            seen.add(s)
            for t, w in moves(s, 2, 1, (1,)*n, roam):
                if t[2] == s[2]:
                    assert (s, w) in moves(t, 2, 1, (1,)*n, roam)
                    assert not any(s[2])
                if t not in seen:
                    queue.append(t)
        components.append(seen)
    assert not roam or len({v for v, _, stacks, _ in components[0] if not any(stacks)}) == n
    for d in range(n):
        def conditional(seen, tag):
            denominator = numerator = 0
            for _, _, stacks, _ in seen:
                w = 2**sum(len(x) for x in stacks[1-tag:d+1])
                denominator += w
                numerator += w*len(stacks[0])
            return F(numerator, denominator)
        def mean(tag):
            return sum(conditional(c, tag) for c in components)/len(components)
        yield mean(0), mean(1)


def tagged(q):
    # Traverse actual mixed labelled states from one start with free empty motion.
    n = len(q)
    todo = [(0, (-1,)*n, ((),)*n, (0,)*n)]
    seen = set()
    while todo:
        s = todo.pop()
        if s in seen:
            continue
        seen.add(s)
        options = list(moves(s, 2, q, (1,)*n, True))
        assert sum(w for _, w in options) < 2*n+2
        for t, w in options:
            assert (s, w) in moves(t, 2, q, (1,)*n, True)
            if t not in seen:
                todo.append(t)
    return F(sum(len(s[2][0]) for s in seen), len(seen))


def bonus(d):
    # Integrals of (1+x)^d and (1+x)^(d+1) on [0,1].
    ratio = F(2**(d+2)-1, d+2)/F(2**(d+1)-1, d+1)
    t = ratio-1
    return t*(1-t)/(1+t)


def sign(lam):
    # Drop the common positive exp(-lambda). Bound the absolute remainder.
    term, score = F(1), F(0)
    for i in range(61):
        score += term*(bonus(i)-F(1, 10))
        term *= lam/(i+1)
    assert 0 <= lam < 62 and abs(score) > term/(1-lam/62)
    return score > 0


def crossing(fun, a, b):
    assert fun(a) and not fun(b)
    for _ in range(30):
        mid = (a+b)/2
        if fun(mid):
            a = mid
        else:
            b = mid
    return float(a), float(b)


if __name__ == '__main__':
    for n in range(2, 6):
        assert averages(n) == list(direct(n, True))
    print('14 environments, 28 means match port enumeration')
    for d, row in enumerate(averages(3)):
        for focal in (1, 2):
            assert tagged((focal,)+(2,)*d+(1,)*(2-d)) == row[focal-1]
    pinned = list(direct(3, False))
    free = averages(3)
    assert pinned[0][0] == free[0][0] and pinned[-1][1] == free[-1][1]
    assert pinned[0][1] != free[0][1]
    print('one specialist of three, free vs fixed component', free[0][1], pinned[0][1])
    print('Poisson bracket', crossing(sign, F(0), F(10)))
    for n in (8, 16, 32, 64, 128):
        rows = averages(n)
        b = [y-x for x, y in rows]
        group = rows[-1][1]-rows[0][0]
        g = [F(3, 8)*group+F(5, 8)*x-F(1, 4) for x in b]
        def positive(lam):
            p = lam/n
            return sum(comb(n-1, i)*p**i*(1-p)**(n-1-i)*x for i, x in enumerate(g)) > 0
        # The crossing count uses Descartes on the polynomial in p/(1-p).
        assert (min(g) > 0 if n < 32 else g[0] > 0 > g[-1])
        print(n, 'group, alone, saturated', *(round(float(x), 7)
              for x in (group, b[0], b[-1])), 'sign changes',
              sum(a*b < 0 for a, b in zip(g, g[1:])), 'n*p', end=' ')
        if min(g) < 0 < max(g):
            assert all(x != 0 for x in g)
            assert sum(a*b < 0 for a, b in zip(g, g[1:])) == 1
            print(crossing(positive, F(0), F(n)))
        else:
            print('one sign', g[0] > 0)
