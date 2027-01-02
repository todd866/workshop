"""Finite phase relay, Python 3.10+, assertions enabled."""
from itertools import product, permutations
from collections import Counter

q = 5
signs = (1, 1, -1, -1)
speeds = (1, 4, 2, 3)
states = list(product(range(q), repeat=4))


def tag(v):
    return sum(x*y for x, y in zip(v, signs)) % q


def advance(v, t):
    return tuple((x+w*t) % q for x, w in zip(v, speeds))


def relay(a, b, e, order, times):
    h = e
    for i, t in zip(order, times):
        h = (h+signs[i]*(advance(a, t)[i]-advance(b, t)[i])) % q
    return ((b[0]+h) % q, *b[1:]), h


assert len(set(speeds)) == 4 and tag(speeds) == 0
for a in states:
    assert all(tag(advance(a, t)) == tag(a) for t in range(q))
    for order in permutations(range(4)):
        _, h = relay(a, states[0], 0, order, (4, 1, 3, 2))
        assert h == tag(a)

# Quotient the sender by its tag after the local port checks.
count = 0
for s in range(q):
    sender = (s, 0, 0, 0)
    images = set()
    for e in range(q):
        outputs = Counter()
        for b in states:
            c, h = relay(sender, b, e, range(4), (0, 2, 4, 3))
            assert tag(c) == (s+e) % q
            old = ((c[0]-h) % q, *c[1:])
            assert old == b and (h-s+tag(old)) % q == e
            images.add((c, h))
            outputs[c] += 1
            count += 1
        assert len(outputs) == q**3 and set(outputs.values()) == {q}
        for i in range(4):
            assert len({c[:i]+c[i+1:] for c in outputs}) == q**3
    assert len(images) == q**5
print(count, "tag/receiver/carrier cases and", len(states)*24, "port schedules passed")
