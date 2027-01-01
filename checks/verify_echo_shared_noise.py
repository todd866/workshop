"""Exact five-reader comparison under common disturbances."""
from fractions import Fraction as Q
from verify_echo_recurrence import counts, weights

a, b, u = Q(18, 25), Q(2, 25), Q(1, 25)


def dot(v, w):
    return sum(x*y for x, y in zip(v, w))


def proposal(x, mode):
    w, d = weights(x, mode)
    return [Q(i, d) for i in w]


def response(v, target):
    return [a*x+b*(i == target)+u for i, x in enumerate(v)]


def score(y, w, v):
    return a*(dot(y, w)-a*dot(w, v)-u)/b+b+u


def pair(c, v):
    return (c-a*a*dot(v, v)-2*u*a-5*u*u+b*b)/(2*b)


def group(k, p):
    # One shared draw for this whole group, independent of other groups.
    return {tuple(k*int(i == j) for i in range(5)): prob for j, prob in enumerate(p)}


def example(mode):
    v = proposal((3, 2, 0, 0, 0), mode)
    p = response(v, 0)
    ans = [Q(0)]*4
    for x, px in group(2, p).items():
        for y, py in group(3, p).items():
            z = [i+j for i, j in zip(x, y)]
            c = Q(sum(i*(i-1) for i in z), 20)
            cross = Q(dot(x, y), 6)
            t = score([Q(i, 5) for i in z], v, v)
            ans = [r+px*py*s for r, s in zip(ans, (pair(c, v), pair(cross, v), t, t*t))]
    assert ans[0] == p[0]+Q(2, 5)*(1-dot(p, p))/(2*b)
    assert ans[1] == ans[2] == p[0]
    print(mode, 'pooled, cross, linear, variance', *(str(z) for z in ans[:3]), ans[3]-ans[2]**2)
    return ans


def check():
    calls = 0
    for x in counts(5):
        models = [proposal(x, m) for m in ('copy', 'vote', 'distinct')]
        for v in models:
            for target in range(5):
                p = response(v, target)
                assert sum(p) == 1 and pair(dot(p, p), v) == p[target]
                for w in models:
                    assert score(p, w, v) == response(w, target)[target]
                    calls += 1
    print(calls, 'candidate checks')
    c, v = example('copy'), example('distinct')
    assert c[0] > v[0] and c[1] < v[1]
    # Three percent shared redraw for copying alone, all reported means in range.
    mixture = c[1]+Q(3, 40)*(c[0]-c[1])
    assert v[1] < mixture < 1
    print('copy at 3% global sharing', mixture)
    assert (v[1]-c[1])/((c[0]-c[1])-(v[0]-v[1])) == Q(25, 37)
    print('pooled reversal beyond', (v[1]-c[1])/((c[0]-c[1])-(v[0]-v[1])))


if __name__ == '__main__':
    check()
