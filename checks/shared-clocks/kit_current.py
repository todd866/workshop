"""Exact checks for KIT_CURRENT.md. Standard library only. Python 3.10+."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, prod

import kit_echo as echo

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def rates(word, load=F(1)):
    """Return integer rates and their common divisor. R=2 throughout."""
    out = []
    for s, t in zip(word, word[1:]+word[:1]):
        x, y = (81 if v == '+' else 145 for v in (s, t))
        a, b = echo.gift(x, y, 0), echo.gift(y, x, 1)
        assert a == b == 6*(s == t)
        direction = (1 if s == '+' else -1) if a > 4 else 0
        out.append((load.numerator*(1+(direction == 1)),
                    load.denominator*(1+(direction == -1))))
    assert prod(F(p, q) for p, q in out) == F(2)**(word.count('+')-word.count('-'))*load**len(word)
    return out, load.denominator


def single(word, load=F(1)):
    """One mobile carrier. Write rho_i = J/p_i + q_i*rho_{i+1}/p_i."""
    row, scale = rates(word, load)
    offset, mult = F(0), F(1)
    for p, q in reversed(row):
        offset = (scale+q*offset)/p
        mult = q*mult/p
    if mult == 1:
        return F(0)
    start = z = offset/(1-mult)
    total = F(0)
    for p, q in reversed(row):
        z = (scale+q*z)/p
        total += z
    assert start == z
    return 1/total


def stationary(matrix):
    """Positive left null vector. Eliminate in integers, solve in fractions."""
    n = len(matrix)
    a = [list(c) for c in zip(*matrix)]
    for i in range(n-1):
        pivot = a[i][i]
        assert pivot != 0
        for j in range(i+1, n):
            v = a[j][i]
            if not v:
                continue
            g = gcd(pivot, v)
            p, q = pivot//g, v//g
            tail = [p*x-q*y for x, y in zip(a[j][i+1:], a[i][i+1:])]
            g = gcd(*tail) or 1
            a[j][i:] = [0]+[z//g for z in tail]
    out = [F(1)]*n
    for i in reversed(range(n-1)):
        out[i] = -sum(a[i][j]*out[j] for j in range(i+1, n) if a[i][j])/a[i][i]
    assert min(out) > 0
    assert all(sum(x*w for x, w in zip(col, out) if x) == 0 for col in zip(*matrix))
    norm = sum(out)
    return [w/norm for w in out]


def current(word, m, load=F(1)):
    n = len(word)
    row, scale = rates(word, load)
    states = {sum(1 << i for i in subset): j
              for j, subset in enumerate(combinations(range(n), m))}
    a = [[0]*len(states) for _ in states]
    moves = []
    for x, j in states.items():
        for i, (p, q) in enumerate(row):
            left, right = 1 << i, 1 << ((i+1) % n)
            if bool(x & left) == bool(x & right):
                continue
            y = x ^ left ^ right
            value = p if x & left else q
            a[j][states[y]] += value
            a[j][j] -= value
            moves.append((i, j, p if x & left else -q))
    pi = stationary(a)
    flows = [F(0)]*n
    for i, j, value in moves:
        flows[i] += pi[j]*value/scale
    assert len(set(flows)) == 1
    odds = prod(F(p, q) for p, q in row)
    assert (flows[0] > 0) == (odds > 1) and (flows[0] < 0) == (odds < 1)
    if m == 1:
        assert flows[0] == single(word, load)
    return flows[0]


def families(w, k):
    assert w >= 1 and k >= 2
    plus = '+'*(2*w+1)
    fast = (plus+'-'*(w+1))*k
    slow = (plus+'-'*w)*(k-1)+plus+'-'*(w+k)
    def hist(s, d):
        return Counter((s+s)[i:i+d] for i in range(len(s)))
    assert len(fast) == len(slow) == (3*w+2)*k
    assert all(hist(fast, d) == hist(slow, d) for d in range(1, w+2))
    assert hist(fast, w+2) != hist(slow, w+2)
    return fast, slow

def adverse():
    """Check the full open-chain generator and the stationary tail calculation."""
    count = 0
    for m in range(2, 12):
        def potential(z):
            holes, acc = 0, 0
            for bit in z[:-1]:
                holes += 1-bit
                acc += 2**holes
            return acc
        for z in product((0, 1), repeat=m):
            v = potential(z)
            drift = (1-z[0])*(potential((1,)+z[1:])-v)+z[-1]*(potential(z[:-1]+(0,))-v)
            for i in range(m-1):
                if z[i] != z[i+1]:
                    zz = z[:i]+(z[i+1], z[i])+z[i+2:]
                    drift += (1 if z[i] else 2)*(potential(zz)-v)
            assert 2*drift == 2*(z[0]-z[-1]*2**(m-sum(z)))-(1-z[0])*v
            count += 1
    print("open-chain generator states", count)


def main():
    adverse()
    for n in range(3, 7):
        for word in map(''.join, product('+-', repeat=n)):
            for m in range(1, n):
                j = current(word, m)
                if len(set(word)) == 1:
                    assert abs(j) == F(m*(n-m), n*(n-1))
    f, s = families(1, 2)
    for m in range(1, 10):
        a, b = current(f, m), current(s, m)
        print("ten sites", m, float(a), float(b))
    for w, k in ((2, 4), (3, 8), (3, 16), (3, 32), (3, 64), (8, 100)):
        f, s = families(w, k)
        for load in (F(1), F(19, 20)):
            a, b = single(f, load), single(s, load)
            assert a > b > 0
            # L = w+k-1 adverse bonds, right load factor and left rate 2.
            assert (b/load)**2 <= (2/load)**(3-w-k)
            print(len(f), w, k, load, float(a), float(b), float(a/b))
    for word in ('++-', '+++--', '++--+-', '++--', '+--'):
        for m in range(1, len(word)):
            current(word, m, F(19, 20))


if __name__ == "__main__":
    main()
