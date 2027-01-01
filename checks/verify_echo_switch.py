"""Bound long-run target agreement with fresh evidence and a moving target."""
from fractions import Fraction as Q
from math import prod, factorial
from verify_echo_recurrence import counts, key, weights

SCALE = 10**14


def kernel(n, mode, s):
    states = sorted(set(map(key, counts(n))))
    index = {x: j for j, x in enumerate(states)}
    dest = [(index[key(y)], y, factorial(n)//prod(map(factorial, y))) for y in counts(n)]
    rows = []
    for x in states:
        if isinstance(mode, Q):
            w, d = weights(x, 'distinct')
            w = [mode.numerator*z+(mode.denominator-mode.numerator)*i*(d//n)
                 for z, i in zip(w, x)]
            d *= mode.denominator
        else:
            w, d = weights(x, mode)
        # 4/5 survival after either consulting the source or the panel.
        a, b = s.numerator, s.denominator
        p = [20*((b-a)*z+a*d*(i == 0))+b*d for i, z in enumerate(w)]
        den = (25*b*d)**n
        row = [0]*len(states)
        for j, y, c in dest:
            row[j] += c*prod(t**k for t, k in zip(p, y))
        assert sum(row) == den
        rows.append(row)
    swaps = [[index[key((x[j],)+x[:j]+x[j+1:])] for j in range(1, 5)] for x in states]
    return states, rows, den, swaps


def limits(data, hazard, replay=False):
    states, rows, den, swaps = data
    n = sum(states[0])
    a, b = hazard.numerator, hazard.denominator
    # Replay score is the expected next full update on the current target.
    if replay:
        reward = [sum(w*y[0] for w, y in zip(row, states)) for row in rows]
    h = [0]*len(states)
    for _ in range(400):
        # h is any integer potential. Bound reward + P h - h for every state.
        value = [SCALE*x[0]+n*z for x, z in zip(states, h)]
        seen = [sum(w*v for w, v in zip(row, value)) for row in rows]
        if replay:
            seen = [z-SCALE*w for z,w in zip(seen, reward)]
        divisor = 4*b*den*n
        delta = [(4*(b-a)*y+a*sum(seen[j] for j in js)+(4*b*SCALE*reward[i] if replay else 0))//divisor-z
                 for i, (y, js, z) in enumerate(zip(seen, swaps, h))]
        if max(delta)-min(delta) <= 100:
            return Q(min(delta), SCALE), Q(max(delta)+1, SCALE)
        h = [z+t for z, t in zip(h, delta)]
    raise AssertionError('interval too wide')


def sweep(n, s):
    modes = ['copy', 'vote', 'distinct']
    models = [kernel(n, m, s) for m in modes]
    for k in (0, 1, 2, 5, 10, 20, 30, 40, 50, 60, 70, 80, 90, 100):
        hazard = Q(k, 100)
        bounds = [limits(data, hazard) for data in models]
        bias = 4*s/(5-4*(1-s)*(1-5*hazard/4))
        assert bounds[0][0] <= (1+4*bias)/5 <= bounds[0][1]
        if k == 80:
            assert all(lo <= (1+4*bias)/5 <= hi for lo, hi in bounds)
            print(n, s, k, 'tie')
            continue
        best = max(range(3), key=lambda i: bounds[i][0])
        assert all(i == best or bounds[i][1] < bounds[best][0] for i in range(3))
        print(n, s, k, *(round(float(x), 7) for x, _ in bounds), modes[best])


if __name__ == '__main__':
    for rate in (Q(1, 10), Q(1, 4), Q(1, 2)):
        sweep(9, rate)

    for i in range(11):
        data = kernel(9, Q(i, 10), Q(1, 10))
        if i in (0, 10):
            lo, hi = limits(data, Q(9, 10), True)
            floor, ceil = limits(data, Q(9, 10))
            base = Q(33, 125)
            assert base-(hi-base)/8 <= ceil and floor <= base-(lo-base)/8
            print('frozen probe', i, float(lo), float(hi))
        print('mix', i, *(round(float(limits(data, Q(k, 10))[0]), 7) for k in (0, 3, 5, 9)))
