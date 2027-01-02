"""Exact operator-competition checks. Python 3, standard library only."""
from fractions import Fraction as Q
from itertools import permutations, product


def compose(a, b):
    return tuple(a[i] for i in b)


def trial(a, b, x):
    # Path enumeration, one unit per fresh site, shared across final types.
    claims = {}
    for n in (1, 2):
        for route in product((a, b), repeat=n):
            y = x
            for f in route:
                y = f[y]
            if y != x:
                claims.setdefault(y, set()).add(route[-1])
    food = len(claims)
    if a == b or not food:
        return food, Q(0)
    p = sum(Q(a in s, len(s)) for s in claims.values()) / food
    return food, 2 * food * p * (1 - p)


def algebra(a, b):
    # Span all words in the two permutation matrices by closing the group.
    ident = tuple(range(len(a)))
    group, todo = {ident}, [ident]
    while todo:
        g = todo.pop()
        for f in (a, b):
            h = compose(f, g)
            if h not in group:
                group.add(h)
                todo.append(h)
    # Sparse elimination over Q gives the real rank for integer matrices.
    basis = {}
    for g in sorted(group):
        row = {(i, j): Q(1) for i, j in enumerate(g)}
        while row:
            k = min(row)
            c = row[k]
            if k not in basis:
                basis[k] = {j: v / c for j, v in row.items()}
                break
            for j, v in basis[k].items():
                row[j] = row.get(j, 0) - c*v
                if not row[j]:
                    del row[j]
    return len(group), len(basis)


def witness(copies, flip):
    sites = list(product(range(3), range(5), range(copies)))
    a, b = [tuple(sites.index(((u+1) % 3, (2*v+i) % 5, w ^ (i*flip)))
                  for u, v, w in sites) for i in range(2)]
    for f in (a, b):
        assert sorted(f) == list(range(len(sites)))
        assert all(trial(f, f, x)[0] == 2 for x in f)
    assert all(trial(a, b, x) == (6, 3) for x in a)
    result = algebra(a, b)
    print(len(sites), "sites, flip", flip, "group order, algebra dimension", result)
    return result


if __name__ == "__main__":
    plain = witness(1, 0)
    twins = witness(2, 0)
    tagged = witness(2, 1)
    assert plain == twins and twins[1] != tagged[1]
    count = 0
    for n in range(1, 6):
        for a, b in product(permutations(range(n)), repeat=2):
            for x in range(n):
                f, r = trial(a, b, x)
                assert f <= 6 and r <= Q(f, 2)
                if a[b[x]] == b[a[x]]:
                    assert f <= 5
                if a == b:
                    assert f <= 2
                count += 1
    print(count, "small starts")
    # A noncommuting pair on the same 15 sites moves only three sites.
    p = (1, 0, 2) + tuple(range(3, 15))
    q = (0, 2, 1) + tuple(range(3, 15))
    assert compose(p, q) != compose(q, p)
    assert max(trial(p, q, x)[0] for x in p) == 2
    for m, c in product(range(1, 6), range(6)):
        u, v = m, c
        for n in range(25):
            assert (u, v) == (3**n*m, 3*3**n*m + 2**n*(c-3*m))
            u, v = 3*u, 3*u+2*v
    print("750 population checks")
