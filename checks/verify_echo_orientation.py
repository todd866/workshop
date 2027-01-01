"""Inherited initial preparations in four-round exchange."""
from verify_echo_pool import CODES, MATCH, MISS, Q, pair


def payoff(i, j, same, stop=False):
    mode = 'opposite' if same else 'same'
    return 1024 * list(pair(i, j, 4, mode, stop=stop))[-1][0]


def matrix(same, stop=False):
    return tuple(payoff(i, j, same, stop)
                 for i in (MATCH, MISS) for j in (MATCH, MISS))


if __name__ == '__main__':
    a, b, c, d = matrix(True)
    assert (a, b, c, d) == (17408, 22974, 17418, 22939)
    e = Q(2717901, 128)
    assert matrix(False) == (a, b, c, e)
    assert matrix(True, True) == (a, Q(30515, 2), c, 15253)
    assert matrix(False, True) == (a, Q(30515, 2), c, Q(1010427, 64))
    for same in (True, False):
        for i in CODES:
            if i not in (MATCH, MISS):
                for j in (MATCH, MISS):
                    assert payoff(i, j, same) < a
    g, l = c-a, d-e
    h = 2*(c*(b-d)+g*d)
    critical = g*l/(2*(h+c*l))
    assert critical == Q(1091455, 4016981758)
    for n in range(-100, 101):
        s = Q(n, 100)
        z = (1+s)/2
        t = 1-s*s
        u = g*l*t/(2*(h+c*l*t))
        r = (b-d+l*t/2)/g
        left = z*(c*r+z*d+(1-z)*e)
        right = (1-z)*(c*r+z*e+(1-z)*d)
        assert left+right == a*r+b
        assert (left*(1-u)+right*u)/(left+right) == z
        assert (u == critical) == (s == 0)
        assert 0 <= u <= critical
        if s == 0:
            assert r/(1+r) == Q(227251, 229811)
        if abs(s) == 1:
            assert r/(1+r) == Q(7, 9)
    print('201 fixed points, 28 alternative readers, closure reversal checked', critical)
