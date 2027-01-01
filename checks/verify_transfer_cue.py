"""Enumerate actions from histories, without assuming the optimal policy."""
from itertools import product
from fractions import Fraction as Q


def optimum(rows):
    # Accumulate signed returns, then evaluate every lookup table.
    totals = {}
    for key, value in rows:
        totals[key] = totals.get(key, 0) + value
    return max(sum(x for x, bit in zip(totals.values(), bits) if bit)
               for bits in product(range(2), repeat=len(totals)))


def check():
    count = 0
    for levels, k, gain, loss in product(range(1, 5), range(11), range(1, 5), range(1, 5)):
        paths = [(10+2*i+s, s, weight*(gain if t == 1 else -loss))
                 for i in range(levels) for s in (-1, 1) for t in (-1, 1)
                 for weight in [k if s == t else 10-k]]
        fixed = optimum((0, v) for x, s, v in paths)
        stock = optimum((x, v) for x, s, v in paths)
        record = optimum(((x, s), v) for x, s, v in paths)
        a = k*gain - (10-k)*loss
        b = (10-k)*gain - k*loss
        delta = min(abs(a), abs(b)) if a*b < 0 else 0
        assert record-stock == (levels-1)*delta
        assert record-fixed == levels*delta
        if gain == loss == 1:
            assert Q(record-stock, 20*levels) == Q(levels-1, levels)*abs(Q(k, 10)-Q(1, 2))
        count += 1
    print(count, "transfer comparisons passed")


if __name__ == "__main__":
    check()
