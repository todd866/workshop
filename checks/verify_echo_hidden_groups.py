"""Conditional value of the carry exchange under parity-constrained sharing."""
from fractions import Fraction as Q
from math import comb
from verify_echo_residual import round_cost
from verify_echo_contrast import law, update


def mix(n, m, target):
    arrays = [{}, {}]
    for j in range(m+1):
        _, states, den = round_cost(n, [2]*j+[1]*(2*(m-j)), target)
        dist = arrays[j%2]
        for key, weight in states.items():
            dist[key] = dist.get(key, 0)+Q(weight*comb(m, j), den*2**(m-1))
    x = [1]
    for _ in range(n):
        x = update(x, law(target, False))
    theta = Q(sum((-1)**(i//2)*z for i, z in enumerate(x)), 250**n)
    def moment(d, f):
        return sum(f(p)*w for (p,c),w in d.items())
    left, right = arrays
    assert all(moment(left, lambda p: p**k) == moment(right, lambda p: p**k)
               for k in range(2*m))
    diff = moment(left, lambda p: (-1)**p)-moment(right, lambda p: (-1)**p)
    assert diff == (theta**2-1)**m / 2**(m-1)
    assert sum(left.values()) == sum(right.values()) == 1
    return arrays


def evaluate(n, m):
    a, b = mix(n, m, 0), mix(n, m, 1)
    k = (143*n*2*m)//125+1
    for i in (0, 1):
        odd = sum(z for d in (a[i], b[i]) for (p,c), z in d.items() if p%2)/2
        if n == 28:
            assert abs(odd-[Q(1, 2), Q(3, 8)][i]) < Q(1, 10**12)
        print(n, m, i, 'odd', float(odd))
        for p in range((k-2*m+1)//2, (k+1)//2):
            rows = [[d.get((p,c), 0) for c in range(2*m+1)] for d in (a[i], b[i])]
            l, r = map(sum, rows)
            if not l+r:
                continue
            rule = sum(rows[int(2*p+c < k)][c] for c in range(2*m+1))
            best = sum(max(x, y) for x, y in zip(*rows))
            print(p, 'A' if l>=r else 'B', *(round(float(z), 8) for z in
                  ((l+r)/2, (rule-max(l,r))/(l+r), (best-max(l,r))/(l+r))))


if __name__ == '__main__':
    hits = []
    for n in range(1, 31):
        a, b = mix(n, 3, 0), mix(n, 3, 1)
        k = 143*n*6//125+1
        for p in range((k-5)//2, (k+1)//2):
            gains = []
            for i in (0, 1):
                rows = [[d.get((p,c), 0) for c in range(7)] for d in (a[i], b[i])]
                l, r = map(sum, rows)
                fine = sum(max(x, y) for x, y in zip(*rows))
                gains.append((fine-max(l, r))/(l+r))
                if (n, p) == (28, 94):
                    assert fine == sum(rows[int(2*p+c < k)][c] for c in range(7))
            if min(gains) < Q(1, 100) < max(gains):
                hits.append((n, p))
    assert hits == [(28, 94)]
    evaluate(28, 3)
    evaluate(44, 3)
    # Compare two rational reference binomials. Error of approximation is
    # bounded by the number of windows times the per-window error.
    for k in range(1, 201):
        good = sum(comb(k,j)*max(4**k, 3**j*5**(k-j)) for j in range(k+1))
        acc = Q(good, 2*8**k)
        assert abs(acc-Q(9, 10)) > Q(k, 10**12)
        if acc > Q(9, 10):
            print('first 90% regime classification', k, float(acc))
            break
    else:
        raise AssertionError('no crossing')
