"""Exact net rewards for fixed training cycles and rolling replacement."""
from fractions import Fraction as F
from verify_echo_revisit import observations, margin, forecast

q = F(2, 25)
a, b = [1-margin(observations(q, t, F(1)))/q for t in (0, q/2)]
assert (a, b) == (F(24, 25), F(3, 50))
adv = [forecast(q, t, 0)-forecast(q, t, 1) for t in (0, q/2)]
assert adv == [q/3, -q/2]


def premium(correlation):
    return q*(5*correlation*(a-b)-(a+b))/24


def exact_path(r):
    # Joint masses that the absent instruction was written and current
    # environment is A or B. A redraw is uniform, including the old value.
    x, y = a/2, b/2
    age = 0
    while True:
        common = (1-r)*(x+y)/2
        x, y = r*x+common, r*y+common
        age += 1
        value = x*adv[0]+y*adv[1]
        assert value == premium(r**age)
        yield value


def cycle(r, training=F(0), upkeep=F(0)):
    assert 0 <= r < 1 and training >= 0 and upkeep >= 0
    total, rate, best, ceiling = -training, F(0), 0, F(0)
    previous = None
    for j, gross in enumerate(exact_path(r), 1):
        net = gross-upkeep
        if previous is not None:
            assert net <= previous
        previous = net
        if net <= 0:
            break
        total += net
        ceiling += net
        candidate = total/(1/q+j)
        if candidate > rate:
            best, rate = j, candidate
    return j-1, ceiling, best, rate


def rolling(r):
    # Independent derivation by the stationary conditional instruction rates.
    x = q*r/(1-(1-q)*r)
    u, v = ((a+b)+x*(a-b))/2, ((a+b)-x*(a-b))/2
    p, s = q*a+(1-q)*u, q*b+(1-q)*v
    assert u == r*p+(1-r)*(p+s)/2
    assert v == r*s+(1-r)*(p+s)/2
    assert (u*adv[0]+v*adv[1])/2 == premium(x)
    return premium(x)


def expiry(r, upkeep=F(0)):
    # Apply the previous decision before acquiring the next one. At age j
    # the previous j-1 updates contained no disagreement.
    mass, value = q, F(0)
    for j, gross in enumerate(exact_path(r), 1):
        if gross <= upkeep:
            break
        value += mass*(gross-upkeep)
        mass *= 1-q
    n = j-1
    x = (1-q)*r
    exact = q*F(1, 24)*(5*(a-b)*q*r*(1-x**n)/(1-x) -
                        (a+b)*(1-(1-q)**n))-upkeep*(1-(1-q)**n)
    assert exact == value
    assert value >= rolling(r)-upkeep
    return n, value


if __name__ == '__main__':
    assert rolling(F(425, 541)) == 0
    assert premium(F(17, 75)) == 0
    for r in map(F, ('0.2', '0.5', '0.75', '0.9', '0.95', '0.99')):
        last, cap, length, rate = cycle(r)
        print('retention', r, 'last positive', last, 'max charge', float(cap),
              'best duration', length, 'gain', float(rate), 'rolling', float(rolling(r)))
        for fee in [F(1, 100), F(1, 20)]:
            for visits in [1, 1/q]:
                _, _, life, result = cycle(r, training=fee*visits)
                print(fee, visits, life, float(result))
        n, value = expiry(r)
        assert n == last
        print('expiry', n, float(value), 'maximum price per revisit', float(value/q),
              'upkeep 0.001', float(expiry(r, F(1, 1000))[1]))
        assert cycle(r, training=cap)[3] == 0
        assert cycle(r, upkeep=F(1, 1000))[1] <= cap
