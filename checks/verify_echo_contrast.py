"""Exact finite histories for a fixed panel and target, with fresh draws."""
from fractions import Fraction as Q
from verify_echo_shared_noise import a, b, proposal, response, score

old = (3, 2, 0, 0, 0)
v, w = (proposal(old, m) for m in ('copy', 'distinct'))
assert [i-j for i,j in zip(w, v)] == [Q(1,10), Q(-1,10), 0, 0, 0]
offset = a*(v[0]-v[1])
assert offset == Q(18, 125)


def law(target, binary):
    p = response(v, target)
    neutral = sum(p[2:])
    assert score(p, w, v)-score(p, v, v) == a*(p[0]-p[1]-offset)/(10*b)
    if binary:
        p[0] += neutral/2
        p[1] += neutral/2
        neutral = 0
    weights = [250*z for z in (p[1], neutral, p[0])]
    assert all(z == int(z) for z in weights) and sum(weights) == 250
    return list(map(int, weights))


def update(mass, weights):
    out = [0]*(len(mass)+2)
    for j, wgt in enumerate(weights):
        if wgt:
            for i, amount in enumerate(mass):
                out[i+j] += amount*wgt
    return out


def check(binary):
    laws = [law(t, binary) for t in range(5)]
    mass = [[1], [1]]
    first = {}
    scale = 1
    for n in range(1, 501):
        mass = [update(z, p) for z,p in zip(mass, laws)]
        scale *= 250
        assert sum(mass[0]) == sum(mass[1]) == scale
        # A strict advantage chooses the vote. Break a tie by copying.
        stop = n+(18*n)//125+1
        good = sum(mass[0][stop:])+sum(mass[1][:stop])
        for group in (1, 5):
            if n % group == 0 and good*5 >= 9*scale:
                first.setdefault(group, n//group)
        if n in (100, 250, 500):
            print('binary', binary, 'draws', n, 'accuracy', float(Q(good, 2*scale)))
    print('first rounds for 90% with one or five independent draws', first)
    return first


def exhaust():
    from itertools import product
    for n in range(9):
        for word in product(range(3), repeat=n):
            for k in range(2*n+2):
                carry, ones = k%2, 0
                for z in word:
                    bit, carry = divmod(carry+z, 2)
                    assert bit in (0, 1)
                    ones += bit
                assert (ones >= (k+1)//2) == (sum(word) >= k)
    print("all words through length eight, including endpoint thresholds")


if __name__ == '__main__':
    exhaust()
    x, y = check(False), check(True)
    assert x[1] < y[1] and x[5] < y[5]
