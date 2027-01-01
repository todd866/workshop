"""Local generation of source choices, followed by a two-class growth comparison."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from verify_echo_hidden_groups import mix

bits = list(product(range(2), repeat=3))


def gates():
    for signs in bits:
        for close in (False, True):
            dist = Counter()
            for x,y,z,w in product(range(2), repeat=4):
                sample = (x^y, y^z, z^(x if close else w))
                dist[tuple(i^j for i,j in zip(sample, signs))] += 1
            assert all(dist[s] == (2 if not close else 4*int(sum(s)%2 == sum(signs)%2))
                       for s in bits)
    for e in (Q(0), Q(1, 100), Q(1, 10), Q(1, 2)):
        odd = sum(e**sum(s)*(1-e)**(3-sum(s)) for s in bits if sum(s)%2)
        assert 1-2*odd == (1-2*e)**3


def value(a, b, n, offset):
    k = 143*n*6//125+1
    return (sum(z for (p,c),z in a.items() if 2*p+offset >= k)
            +sum(z for (p,c),z in b.items() if 2*p+offset < k))/2


def budget(m, d, mutation):
    u = (1-(1-2*mutation)**3)/2
    # The smaller root is at most m. Test the larger against m/(1-fee).
    def wins(fee):
        x = m/(1-fee)
        return (x-(1-u)*(m+d))*(x-(1-u)*(m-d)) < u*u*(m+d)*(m-d)
    lo, hi = Q(0), Q(1, 2)
    assert wins(lo) and not wins(hi)
    for _ in range(52):
        mid = (lo+hi)/2
        if wins(mid):
            lo = mid
        else:
            hi = mid
    assert wins(lo) and not wins(hi)
    if mutation == 0:
        assert lo <= abs(d)/(m+abs(d)) <= hi
    return float(10**6*lo)


if __name__ == '__main__':
    gates()
    for n in (1, 4, 12, 28, 44):
        a, b = mix(n, 3, 0), mix(n, 3, 1)
        for offset in (0, 3):
            x,y = [value(a[i], b[i], n, offset) for i in (0, 1)]
            m,d = (x+y)/2, (x-y)/2
            print(n, offset, float(x), float(y), 'max ppm',
                  *(budget(m,d,e) for e in (Q(0), Q(1, 10000), Q(1, 100))))
            if n == 44:
                assert (d > 0) == (offset == 3)
