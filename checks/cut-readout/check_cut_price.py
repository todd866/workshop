"""Exact labelled star controls. Run with Python 3, assertions enabled."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict

records = defaultdict(set)
for arms in product(range(1, 25), repeat=3):
    # Fix the three boundary labels, then minimize over the two hub labels.
    cuts = tuple(min(sum(w for w, label in zip(arms, labels) if label != hub)
                     for hub in (0, 1))
                 for labels in product((0, 1), repeat=3))
    W = sum(arms)
    resistance = 1 / sum(F(1, a) for a in arms)
    ratio = 2 * W / (W - resistance)
    singles = (cuts[4], cuts[2], cuts[1])
    assert (ratio == F(9, 4)) == (len(set(singles)) == 1)
    assert ratio <= F(9, 4)
    if 2 * max(arms) >= W:
        assert ratio <= F(20, 9)
        assert 2 * max(singles) == sum(singles)
    else:
        assert singles == arms and 2 * max(singles) < sum(singles)
    records[cuts].add(ratio)

ambiguous = [v for v in records.values() if len(v) > 1]
assert ambiguous and max(map(max, ambiguous)) == F(20, 9)
print(24**3, "stars,", len(records), "records,", len(ambiguous), "ambiguous")
