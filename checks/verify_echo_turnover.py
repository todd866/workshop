"""Timer-free retention, scored against the same learned decisions and timed expiry."""
from fractions import Fraction as F
from math import comb, expm1, log1p
from verify_echo_expiry import q, a, b, adv, premium, rolling, expiry

u = 1-q


def single(r, s):
    return q*s*(75*r/(1-u*r*s)-17/(1-u*s))/5000


def stationary(r, s):
    # Probability of acting on the absent instruction in each environment.
    mean = s*q*(a+b)/(2*(1-u*s))
    delta = s*r*q*(a-b)/(2*(1-u*s*r))
    x, y = mean+delta, mean-delta
    z, w = s*(q*a+u*x), s*(q*b+u*y)
    assert x == r*z+(1-r)*(z+w)/2
    assert y == r*w+(1-r)*(z+w)/2
    return (x*adv[0]+y*adv[1])/2


def many(r, s, n):
    # Expand 1-(1-s^age)^n. All copies are replaced on the next disagreement.
    return sum((-1)**(k+1)*comb(n, k)*single(r, s**k) for k in range(1, n+1))


def bracket(r):
    def slope(s):
        return 75*r*(1-u*s)**2-17*(1-u*r*s)**2
    if slope(0) <= 0:
        return F(0), F(0)
    if slope(1) >= 0:
        return F(1), F(1)
    lo, hi = F(0), F(1)
    for _ in range(40):
        mid = (lo+hi)/2
        if slope(mid) > 0:
            lo = mid
        else:
            hi = mid
    assert slope(lo) > 0 >= slope(hi)
    return lo, hi


if __name__ == '__main__':
    for r in map(F, ('0.2', '0.5', '0.75', '0.9', '0.95', '0.99')):
        lo, hi = bracket(r)
        assert single(r, 1) == rolling(r)
        _, timed = expiry(r)
        grid = [F(i, 100) for i in range(101)]
        for s in grid:
            assert stationary(r, s) == single(r, s) <= timed
            assert single(r, s) <= max(single(r, lo), single(r, hi))
        print('retention', r, 'survival', float(lo), 'permanent, optimum, timed',
              *(float(x) for x in (rolling(r), single(r, lo), timed)))
        for s in (F(1, 2), F(4, 5)):
            scores = [many(r, s, n) for n in range(1, 17)]
            assert max(scores) <= timed
            assert scores[1] == 2*single(r, s)-single(r, s*s)
            print('survival', s, 'best count', scores.index(max(scores))+1,
                  'one, two, best, sixteen', *(float(x) for x in
                  (scores[0], scores[1], max(scores), scores[-1])))


    r, s = F(3, 4), F(4, 5)
    scores = [F(0)]+[many(r, s, i) for i in range(1, 5)]
    increments = [b-a for a, b in zip(scores, scores[1:])]
    assert min(increments[:3]) > 0 > increments[3]
    print('marginal price per refresh', [float(x/q) for x in increments])
    L, best = expiry(r)
    assert L == 5
    for m in (2, 4, 10, 100):
        n = m**(2*L+1)
        # Numerical illustration only. Beyond age 60 the survival
        # probability is bounded by n*m^(-122) for m >= 2.
        value = sum(float(q*u**(j-1)*premium(r**j)) *
                    -expm1(n*log1p(-m**(-2*j))) for j in range(1, 61))
        print('m', m, 'copies', n, 'gain', value, 'timed fraction', value/float(best))
