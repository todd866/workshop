"""Exact finite controls for CUT_READOUT.md. No continuum solver is used."""
from fractions import Fraction as F
from itertools import product


def best(rows):
    """Equal priors. Each column can be assigned to a maximizing row."""
    assert all(sum(row) == 1 and min(row) >= 0 for row in rows)
    assert len({len(row) for row in rows}) == 1
    return sum(map(max, zip(*rows)))/len(rows)


def cap(row, r):
    return row[:r]+[sum(row[r:])]


def check():
    examples = repeats = 0
    for n, s, shift in product(range(2, 10), (F(i, 8) for i in range(9)), (0, 1, 9)):
        rows = []
        for i in range(n):
            row = [s/3, 2*s/3]+[F(0)]*(n+shift)
            row[2+shift+i] = 1-s
            rows.append(row)
        assert best(rows) == 1-s+s/n
        assert best([cap(row, 2+shift) for row in rows]) == F(1, n)
        # Same survival and degree of escape, but repeated codewords convey nothing.
        assert best([rows[0]]*n) == F(1, n)
        for k in range(1, 5):
            # M=max of k independent readings. Its CDF is the kth power.
            block = []
            for row in rows:
                u = F(0)
                increments = []
                for p in row:
                    increments.append((u+p)**k-u**k)
                    u += p
                block.append(increments)
            assert best(block) == 1-s**k+s**k/n
            repeats += 1
        examples += 1

    # All pairs of laws on three bins with denominator eight.
    simplex = [(F(i, 8), F(j, 8), F(8-i-j, 8))
               for i in range(9) for j in range(9-i)]
    for a, b in product(simplex, repeat=2):
        shared = sum(map(min, zip(a, b)))
        assert best([a, b]) == 1-shared/2

    # Prefix mass with a moving single tail. The cap can grow and still fail.
    for j in range(2, 29):
        rows = []
        for off in (0, 1, 2):
            row = [F(2, 3)]+[F(0)]*((j+2)**2)
            row[(j+off)**2] = F(1, 3)
            rows.append(row)
        assert best([cap(row, j) for row in rows]) == F(1, 3)
        assert best(rows) == F(5, 9)
    print(examples, 'shell families,', repeats, 'maxima,',
          len(simplex)**2, 'binary comparisons, 27 growing caps')


if __name__ == '__main__':
    check()
