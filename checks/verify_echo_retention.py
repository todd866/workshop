"""Exact one-step checks on the five-phase count lattice."""
from verify_echo_recurrence import counts, weights
from fractions import Fraction as Q
from math import ceil, log


def check(n):
    seen = 0
    for x in counts(n):
        if 2*x[0] < n or 100*max(x[1:]) > 13*n:
            continue
        seen += 1
        w, d = weights(x, 'vote')
        m = [3*d+50*i for i in w]
        assert sum(m) == 65*d
        assert 8*m[0] >= 261*d and 40*max(m[1:]) <= 333*d
        assert 16*sum(i*i for i in x) >= 5*n*n
    print(n, seen)
    assert seen


if __name__ == '__main__':
    for n in (8,16,24,32,40):
        check(n)
    assert Q(261,8*65)-Q(1,2) == Q(13,100)-Q(333,40*65) == Q(1,520)
    for t in (100, 10000, 1000000):
        size = ceil(135200*log(500*t))
        print(t, size, "log probability of no common reset", t*log(10/13))


def sample(rng, n, w):
    total = sum(w)
    x = []
    for a in w[:-1]:
        z = rng.binomialvariate(n, a/total)
        x.append(z)
        n -= z
        total -= a
    return x + [n]


def trial(rng, n, gap):
    if gap:
        x = sample(rng, n, [2,1,1,1,1])
    else:
        x = [6*n//10] + [n//10]*4
    safe = True
    for step in range(1, gap+501):
        w,d = weights(x, 'vote')
        m = [3*d+50*i for i in w]
        if step == gap and gap:
            m = [5*i for i in m]
            m[0] += 65*d
        x = sample(rng, n, m)
        if step > gap and (2*x[0] < n or 100*max(x[1:]) > 13*n):
            safe = False
    return safe, 2*x[0] >= n


if __name__ == '__main__':
    from random import Random
    rng = Random(41307)
    for n in (1000, 10000, 100000, 1000000, 10000000):
        for gap in (0,19,20):
            stats = [trial(rng,n,gap) for _ in range(100)]
            print(n, gap, *(sum(v) for v in zip(*stats)))
