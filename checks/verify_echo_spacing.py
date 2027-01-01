"""Rational enclosures for acquisition and withdrawal. No floating-point decisions."""
from fractions import Fraction as Q


def vote(b):
    return 2*b*(6+3*b-4*b*b)/13


def pulse(b, strength):
    return strength + (1-strength)*b


def bounds(b, scale):
    return Q(b*scale//1, scale), Q(-(-b*scale//1), scale)


def evolve(lo, hi, scale):
    assert 0 <= lo <= hi <= 1
    return bounds(vote(lo), scale)[0], bounds(vote(hi), scale)[1]


def cutoff(strength, scale):
    lo, hi = bounds(strength, scale)
    for gap in range(1, 501):
        lo, hi = evolve(lo, hi, scale)
        a, b = pulse(lo, strength), pulse(hi, strength)
        if b < Q(1,4):
            return gap-1
        assert a > Q(1,4), (gap, a, b)
    raise AssertionError("gap limit")


if __name__ == '__main__':
    assert all(vote(x) == x for x in (Q(0), Q(1,4), Q(1,2)))
    for strength in (Q(3,20), Q(1,6), Q(1,5)):
        k = cutoff(strength, 10**6)
        assert k == cutoff(strength, 10**15)
        print(strength, 'last successful separation', k)
    assert cutoff(Q(1,6), 10**6) == 19
    for gap in (19,20):
        scale = 10**15
        lo, hi = bounds(Q(1,6), scale)
        for _ in range(gap):
            lo, hi = evolve(lo, hi, scale)
        lo, hi = (pulse(x, Q(1,6)) for x in (lo,hi))
        print(gap, 'second pulse', float(lo), float(hi))
        for _ in range(500):
            lo, hi = evolve(lo, hi, scale)
        print('after 500', float(lo), float(hi))
        assert (lo > Q(499,1000) if gap == 19 else hi < Q(1,1000))


def finite(n):
    from verify_echo_recurrence import counts, key, weights
    from math import factorial, prod
    states = sorted(set(map(key, counts(n))))
    index = {s:i for i,s in enumerate(states)}
    dest = [(index[key(y)], y, factorial(n)//prod(map(factorial, y))) for y in counts(n)]

    def row(w):
        out = [0]*len(states)
        for i,y,c in dest:
            out[i] += c*prod(a**j for a,j in zip(w,y))
        assert sum(out) == sum(w)**n
        return out

    def transition(x, exposed):
        w,d = weights(x, 'vote')
        p = [50*i+3*d for i in w]
        if exposed:
            p = [5*i for i in p]
            p[0] += 65*d
        return row(p)

    free, cue = [list(zip(*(transition(x,c) for x in states))) for c in (False,True)]

    def step(v, matrix):
        return [sum(a*b for a,b in zip(v,col)) for col in matrix]

    def bias(v):
        return (5*Q(sum(x[0]*a for x,a in zip(states,v)), n*sum(v))-1)/4

    v = row([2,1,1,1,1])
    assert bias(v) == Q(1,6)
    results = []
    for gap in range(1,21):
        v = step(v, free)
        if gap in (19,20):
            u = step(v, cue)
            values = [bias(u)]
            for t in range(1,51):
                u = step(u, free)
                if t in (10,50):
                    values.append(bias(u))
            print(n, gap, *(float(a) for a in values))
            assert 0 < values[2] < values[1] < values[0] < Q(1,4)
            results.append(values)
    assert all(a>b for a,b in zip(*results))


if __name__ == '__main__':
    for n in (5,9):
        finite(n)
