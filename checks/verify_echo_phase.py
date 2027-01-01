"""Compete count readers and phase shears using exact success probabilities."""
from itertools import product, combinations_with_replacement
from collections import Counter
from math import prod, comb, factorial
from verify_echo_triples import B, F, J, counts, margin

den = 100*B**3


def phase(f, m, offset, flat=False):
    law = counts(f, 100*f**3*(1 if flat else (m if offset % m == 0 else 0)))
    # Independent check by enumerating the actual registers and gates.
    raw = [0]*4
    zs = range(m) if flat else [0]
    for x, y, z in product(range(m), range(m), zs):
        out = (x+y+z+offset) % m
        assert (out-x-y-offset) % m == z
        gates = [m*f if i == 0 else 0 for i in (x, y, out)]
        for word in product((0, 1), repeat=3):
            raw[sum(word)] += prod(p if bit else B-p for bit, p in zip(word, gates))
    assert all(100*x == y*m*m*len(zs) for x, y in zip(raw, law))
    return law


catalog = {}
for m in range(1, 6):
    for f in (F, J):
        for i in range(m):
            catalog[f, m, i] = phase(f, m, i)
            assert phase(f, m, i, True) == counts(f, 100*f**3)


def fitness(m, d, r, mask):
    p, q = catalog[F, m, (d+r) % m], catalog[J, m, d]
    return sum(p[i] if mask >> i & 1 else q[i] for i in range(4))


for m in range(1, 6):
    options = {(d, r, mask): fitness(m, d, r, mask)
               for d, r, mask in product(range(m), range(m), range(16))}
    top = max(options.values())
    winners = [k for k in options if options[k] == top]
    print(m, top/(2*den), len(winners), winners[:4], 'fixed response',
          max(v for (d, r, _), v in options.items() if r == 0)/(2*den))
assert set(winners) == {(0, r, 5) for r in range(1, 5)}

# Strict one-coordinate uphill moves, chosen uniformly among improvements.
def better(d, r, mask):
    adjacent = {(a, r, mask) for a in range(m)} | {(d, a, mask) for a in range(m)}
    adjacent.update((d, r, mask ^ (1 << i)) for i in range(4))
    return [z for z in sorted(adjacent) if options[z] > options[d, r, mask]]


from fractions import Fraction
reach = {}
for z in sorted(options, key=options.get, reverse=True):
    moves = better(*z)
    reach[z] = sum((reach[x] for x in moves), Fraction())/len(moves) if moves else Fraction(z in winners)
print('uniform start', float(sum(reach.values())/len(reach)), 'absorbing',
      Counter(mask for d, r, mask in options if not better(d, r, mask)))
print('unresponsive start', float(sum(reach[d, 0, mask] for d in range(m) for mask in range(16))/(16*m)))

p, q = catalog[F, 5, 1], catalog[J, 5, 0]
for n in range(1, 31):
    rows = []
    for ks in combinations_with_replacement(range(4), n):
        mult = factorial(n)//prod(factorial(ks.count(j)) for j in range(4))
        rows.append((mult*prod(p[i] for i in ks), mult*prod(q[i] for i in ks)))
    assert sum(x for x, _ in rows) == sum(y for _, y in rows) == den**n
    if margin(rows, den**n) > 0:
        print('first full triplet batch', n)
        break
else:
    raise AssertionError

for mask in range(1, 8):
    a, b = (sum(z for i, z in enumerate(law) if mask >> i & 1) for law in (p, q))
    for n in range(1, 301):
        rows = [(comb(n, j)*a**j*(den-a)**(n-j), comb(n, j)*b**j*(den-b)**(n-j))
                for j in range(n+1)]
        if margin(rows, den**n) > 0:
            print('mask', mask, 'first', n)
            break
    else:
        print('mask', mask, 'above 300')
