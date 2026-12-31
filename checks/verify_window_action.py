"""Check every proper marginal, encoder and two-command decoder."""
from collections import Counter
from fractions import Fraction as F
from itertools import product

bits = (0, 1)
states = list(product(bits, repeat=4))
commands = list(product(bits, repeat=2))
laws = []
for parity in bits:
    law = Counter()
    for x in states:
        if sum(x) == 3:
            law[x] += F(9, 100)
        if sum(x) % 2 == parity:
            law[x] += F(2, 25)
    assert sum(law.values()) == 1
    laws.append(law)


def marginal(law, mask):
    out = Counter()
    for x, p in law.items():
        out[tuple(a for a, keep in zip(x, mask) if keep)] += p
    return out


for mask in states:
    assert (marginal(laws[0], mask) == marginal(laws[1], mask)) == (sum(mask) < 4)

# Window follows two swaps, action follows the first sign.
targets = [(1 ^ u ^ v, u) for u, v in commands]
assert sorted(targets) == commands
x = F(153, 14276)
miss = (1-x)/22 + 21*x/22
reader = 6*(1-miss)-6*miss-5-7*(miss-x)
assert reader == F(375, 14276)
for law in laws:
    def value(t, o):
        return sum(p*F(6 if t[1] == o[1] else -6,
                       1 if t[0] == o[0] else 1+sum(s)) for s, p in law.items())

    table = {(t, o): value(t, o) for t in targets for o in commands}
    scores = [sum(table[t, dec[b]] for t, b in zip(targets, enc))/4-4
              for enc in states for dec in product(commands, repeat=2)]
    assert len(scores) == 256
    assert max(scores) == sum(table[t, (0, t[1])] for t in targets)/4-4
    busy = table[(0, 0), (1, 0)]
    assert max(scores) == (6+busy)/2-4
    assert (max(scores) > reader) == (law == laws[0])
    print('Shared receipts', busy, 'best simple', max(scores), 'reader', reader)
print('Break-even mixture', (reader+F(1, 100))*F(125, 6))
