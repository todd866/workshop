"""Mutation and selection on inherited encodings, exact integer certificates."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, prod
from kit_vocab import live, fee, ALL, CAP

N = 256
L = 15


@lru_cache(None)
def value(a):
    return 1+live(a, N)-fee(a)


def count_profile(bits):
    return tuple(w-((bits >> (w-1)) & ((1 << w)-1)).bit_count() for w in ALL)


def score(a):
    return value(a)/(value(CAP)-value(a))


def check_tail():
    def off(x):
        return (1+x)**L-1

    def bound(x):
        return off(x*x)/(F(1, 100)-off(x))

    top = value(CAP)
    profiles = list(product(*(range(i+1) for i in ALL)))
    assert all(value(a)*100 < 99*top for a in profiles if a != CAP)
    assert all(value(a) > 0 for a in profiles)
    restricted = [a for a in profiles if a[-1] and a != ALL]
    second = max(restricted, key=value)
    gap = score(ALL)-score(second)
    singles = {(1,1,4,0), (1,2,3,0)}
    g_lower = min(map(score, singles))-max(score(a) for a in profiles
              if a not in singles and (a[1] < 2 or a[2] < 4))
    empty = (0,2,4,8)
    g_empty = score(empty)-max(score(a) for a in profiles if not a[0] and a != empty)
    seven = (1,2,4,7)
    g_seven = score(seven)-max(score(a) for a in profiles if 0 < a[3] < 8 and a != seven)
    print("exchange margins for lower, empty, proper full", *map(float,(g_lower,g_empty,g_seven)))
    assert min(g_lower, g_empty, g_seven) > F(1,40)
    ascending = [score((1, 2, 4, j)) for j in range(1, 9)]
    minimum = min(b-a for a, b in zip(ascending, ascending[1:]))
    x, y = F(1, 10**6), F(1, 2500)
    assert off(y) < F(1, 100)
    upper = bound(y)*x*x/y**4
    lower = 1500*100*bound(x)
    assert upper+lower < F(1, 40) < F(1, 5) < min(gap, minimum)
    print("second profile, exchange gap, smallest one-wire gap, error bound",
          second, *map(float, (gap, minimum, upper+lower)))


@lru_cache(None)
def mutation(b, k, den):
    """Integer weight from a parent with i ones to offspring with j ones."""
    m = []
    for i in range(b+1):
        row = [0]*(b+1)
        for lost, added in product(range(i+1), range(b-i+1)):
            f = lost+added
            row[i-lost+added] += comb(i, lost)*comb(b-i, added)*k**f*(den-k)**(b-f)
        assert sum(row) == den**b
        m.append(row)
    return m


def classes(sizes, mu):
    dims = tuple(b+1 for b in sizes)
    n = prod(dims)
    blocks = []
    for axis, b in enumerate(sizes):
        if not b:
            continue
        matrix = mutation(b, mu.numerator, mu.denominator)
        stride = prod(dims[axis+1:])
        block = []
        for u in range(n):
            j = u//stride % (b+1)
            block.append(tuple((u+(i-j)*stride, a) for i, a in enumerate(matrix[j])))
        blocks.append(block)
    return blocks


def architecture(j):
    # Group bits by exchangeability. A perturbation at the first full
    # word changes j decisions in total. Each other input changes just one.
    if j == 'reference':
        sizes = (1, 1, 1, 1, 3, 1, 7)

        def decode(z):
            e, a, b, c, d, f, g = z
            return 1-e, b if a else 2-b, d if c else 4-d, g if f else 8-g
    elif j in ('complements', 'optimal'):
        # Last eight columns: all full words, then all except one of
        # the last seven. Reference bit is distinguished.
        sizes = (1, 2, 4, 1, 7)

        def decode(z):
            e, b, d, f, g = z
            return 1-e, 2-b, 4-d, g if (f+g+e*(j == 'optimal'))%2 else 8-g
    else:
        sizes = (1, 2, 4, 1, j-1, 8-j)

        def decode(z):
            e, b, d, f, g, h = z
            return 1-e, 2-b, 4-d, 8-h-(j-g if f else g)
    assert sum(sizes) == L
    profiles = [decode(z) for z in product(*(range(i+1) for i in sizes))]
    return sizes, profiles


def check_projection(name, sizes, profiles, mu):
    # Independent exhaustive decode and one-bit neighbour counts.
    dims = tuple(b+1 for b in sizes)
    strides = [prod(dims[i+1:]) for i in range(len(sizes))]
    groups = []
    start = L
    for b in sizes:
        start -= b
        groups.append(((1 << b)-1) << start)
    indices = []
    for u in range(2**L):
        idx = sum((u & g).bit_count()*s for g, s in zip(groups, strides))
        indices.append(idx)
        # Convert the most-significant-block ordering to kit_vocab bit order.
        z = int(f"{u:015b}"[::-1], 2)
        if name == 'reference':
            from kit_vocab import recode
            z = recode(z)
        elif name in ('complements', 'optimal'):
            t = z >> 7
            z = (z & 127) | (((t & 254) ^ (255 if (t.bit_count()+(name == "optimal")*(z & 1))%2 else 0)) << 7)
        elif z & 128:
            z ^= ((1 << name)-2) << 7
        assert profiles[idx] == count_profile(z)
    assert len(set(indices)) == len(profiles)
    for b in set(sizes):
        matrix = mutation(b, mu.numerator, mu.denominator)
        for i in range(b+1):
            row = [0]*(b+1)
            for mask in range(1 << b):
                f = mask.bit_count()
                row[((1 << i)-1 ^ mask).bit_count()] += (
                    mu.numerator**f*(mu.denominator-mu.numerator)**(b-f))
            assert row == matrix[i]


def certify(name, mu=F(1, 100)):
    sizes, profiles = architecture(name)
    check_projection(name, sizes, profiles, mu)
    steps = classes(sizes, mu)
    weights = [value(a) for a in profiles]
    scale = 10**36
    floor = [int(w*scale) for w in weights]
    denom = mu.denominator**L
    v = [scale]*len(profiles)
    for t in range(1, 2001):
        y = v
        for block in steps:
            y = [sum(c*y[i] for i, c in row) for row in block]
        if t % 40 == 0:
            low = min((a*b)//(denom*c) for a, b, c in zip(y, floor, v))
            high = max((a*(b+1))//(denom*c)+1 for a, b, c in zip(y, floor, v))
            if high-low < scale//10**8:
                assert all(c > 0 and low*denom*c <= a*b and
                           a*(b+1) < high*denom*c for a, b, c in zip(y, floor, v))
                print(name, len(v), t, f"{low/scale:.10f}", f"{high/scale:.10f}")
                return F(low, scale), F(high, scale), F(min(v), max(v))
        v = [max(1, (a*b)//(2*denom*scale)) for a, b in zip(y, floor)]
        adjust = max(v)
        v = [x*scale//adjust for x in v]
    raise ArithmeticError((name, (high-low)/scale))


def reversible_check():
    # For each nonempty subset of seven exceptions, count the pivot parity.
    # An optional coupling to the empty input is inverted by the same operation.
    for n in ('optimal', 'complements'):
        outputs = set()
        for z in range(1 << L):
            t = z >> 7
            pivot = (t.bit_count()+(n == 'optimal')*(z & 1))%2
            outputs.add((z & 127) | (((t & 254) ^ (255 if pivot else 0)) << 7))
        assert len(outputs) == 1 << L


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check_tail()
    mu = F(1, 1000001)
    assert (1-mu)**L * value(CAP) > 1 and F(1,2) < min(
        value(a) for a in product(*(range(i+1) for i in ALL)))
    eps = F(1, 10**108)
    gap = F(1,40)*F(1,10**12)
    assert 4*eps/(mu**L*gap) < F(1,5000)
    assert (1-(1-mu)**L+eps/value(CAP))*100 < F(16,10000)
    from kit_vocab import span
    assert F(9984,10000)*span(CAP, N) > F(164,1000)
    reversible_check()
    names = ['reference', *range(1, 9), 'complements', 'optimal']
    results = {j: certify(j) for j in names}
    for i, j in zip(names, names[1:]):
        assert results[i][1] < results[j][0], (i, j)
    assert all(results[j][0]-results[j-1][1] > F(4, 100000) for j in range(2, 9))

    delta = results[8][0]-max(results[i][1] for i in range(1,8))
    vmin = min(results[i][2] for i in range(1,8))
    print("seven-switch gap, min witness, 99% sufficient modifier rate",
          float(delta), float(vmin), float(delta*vmin/100))
