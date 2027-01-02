"""Exhaust every nonempty simple link set on six sites. No external packages."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import factorial


def rate(k, bits, c):
    return max(0, k*(k+1)-c*bits)*Q(factorial(k), k**k)


def main():
    links = [2**i + 2**j for i, j in combinations(range(6), 2)]
    records = [sum(((z & e).bit_count() % 2) << i for i, e in enumerate(links))
               for z in range(64)]
    for i, j in combinations(range(len(links)), 2):
        assert set(Counter(r & (2**i + 2**j) for r in records).values()) == {16}
    prices = (Q(1, 2), Q(3, 5), Q(4, 5))
    rows = Counter()
    for mask in range(1, 1 << len(links)):
        counts = Counter(r & mask for r in records)
        n = len(counts)
        assert n & (n-1) == 0 and set(counts.values()) == {64//n}
        k, bits = mask.bit_count(), n.bit_length()-1
        if k == 3:
            a, b, c = [e for i, e in enumerate(links) if mask >> i & 1]
            assert (bits == 2) == (a ^ b ^ c == 0)
            assert (bits == 2) == ((a | b | c).bit_count() == 3)
        rows[k, bits] += 1
    assert sum(rows.values()) == 32767
    assert rows[3, 2] == 20 and rows[3, 3] == 435
    for price, expected in zip(prices, (105, 125, 20)):
        for joint in (False, True):
            scores = {s: rate(s[0], s[1] if joint else s[0], price) for s in rows}
            top = max(scores.values())
            winners = {s: rows[s] for s in scores if scores[s] == top}
            assert sum(winners.values()) == (expected if joint else 105)
            print(price, "joint" if joint else "separate", top, winners)
    # Every pair of error bits stays independent even with a noisy third bit.
    for j in range(101):
        counts = Counter()
        for a in (0, 1):
            for b in (0, 1):
                for error, weight in ((0, 100-j), (1, j)):
                    row = a, b, a ^ b ^ error
                    for i, k in combinations(range(3), 2):
                        counts[i, k, row[i], row[k]] += weight
        assert len(counts) == 12 and set(counts.values()) == {100}


if __name__ == "__main__":
    main()
