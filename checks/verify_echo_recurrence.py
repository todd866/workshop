"""Integer propagation of a five-phase population with independent redraws."""
from fractions import Fraction as Q
from itertools import product
from math import factorial, prod


def counts(n, k=5):
    if k == 1:
        yield (n,)
        return
    for i in range(n+1):
        for rest in counts(n-i, k-1):
            yield (i,)+rest


def key(x):
    return (x[0],)+tuple(sorted(x[1:]))


def weights(x, mode):
    n = sum(x)
    if mode == 'copy':
        return x, n
    if mode == 'distinct':
        d = n*(n-1)*(n-2)
        return tuple(i*(i-1)*(n-2)+i*((n-1)*(n-2)-sum(j*(j-1) for j in x)+2*(i-1))
                     for i in x), d
    return tuple(i*(n*n-sum(j*j for j in x)+i*n) for i in x), n**3


def verify(n):
    for x in counts(n):
        panel = [j for j, c in enumerate(x) for _ in range(c)]
        a, b = [0]*5, [0]*5
        for i, j, k in product(range(n), repeat=3):
            z = panel[j] if panel[j] == panel[k] else panel[i]
            a[z] += 1
            if len({i, j, k}) == 3:
                b[z] += 1
        assert tuple(a) == weights(x, 'vote')[0]
        assert tuple(b) == weights(x, 'distinct')[0]
        assert all(u-v == (3*n-2)*c for u, v, c in zip(a, b, x))


def run(n, mode, r=Q(4, 5), rounds=40):
    # Rival permutations have identical transitions to each sorted class.
    states = sorted(set(map(key, counts(n))))
    dest = [(states.index(key(y)), y, factorial(n)//prod(map(factorial, y))) for y in counts(n)]
    rows = []
    for x in states:
        w, d = weights(x, mode)
        p = [5*r.numerator*i+(r.denominator-r.numerator)*d for i in w]
        den = (5*r.denominator*d)**n
        row = [0]*len(states)
        for index, y, c in dest:
            row[index] += c*prod(i**j for i, j in zip(p, y))
        assert sum(row) == den
        rows.append(row)
    initial = [int(x[0] == n) for x in states]
    alive = all_paths = initial
    rivals = [2*max(x[1:]) > n for x in states]
    median = None
    scale = 1
    def push(v):
        return [sum(a*b for a, b in zip(v, col)) for col in zip(*rows)]
    for t in range(1, rounds+1):
        scale *= den
        all_paths = push(all_paths)
        alive = [0 if hit else z for hit, z in zip(rivals, push(alive))]
        assert sum(all_paths) == scale
        mean = Q(sum(x[0]*z for x, z in zip(states, all_paths)), n*scale)
        if mode == 'copy' or t == 1:
            assert mean == (1+4*r**t)/5
        if median is None and 2*sum(alive) <= scale:
            median = t
        if t in (5, 20):
            home = Q(sum(z for x, z in zip(states, all_paths) if 2*x[0] > n), scale)
            rival = Q(sum(z for hit, z in zip(rivals, all_paths) if hit), scale)
            ever = 1-Q(sum(alive), scale)
            assert rival <= ever and home+rival <= 1
            print(n, mode, t, *(round(float(z), 6) for z in (mean, home, rival, ever)))
            if t == 20:
                snapshot = mean, home, rival, ever
    print(n, mode, "median first rival", median)
    return snapshot, median


if __name__ == '__main__':
    for size in (3, 5, 7, 9):
        verify(size)
        copy, vote, separate = [run(size, m) for m in ('copy', 'vote', 'distinct')]
        assert copy[1] < vote[1] < separate[1]
        if size == 9:
            assert vote[0][2] > copy[0][2] and vote[0][3] < copy[0][3]
    assert all((n*n - 15*n + 10 > 0) == (n >= 15) for n in range(3, 101))
