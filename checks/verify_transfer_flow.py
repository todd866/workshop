"""Check the pool readout and enumerate finite offer pairs independently."""
from fractions import Fraction as Q
from itertools import product

from verify_transfer_cue import optimum


def flow(x, y, s, r):
    moved = (1-r)*(x+s-y)/2
    a, b = x+s-moved, y+moved
    assert a+b == x+y+s and a-b == r*(x-y+s)
    return a, b


def check():
    e = Q(1, 6)
    for i in range(120):
        r = Q(i, 120)
        B = r/(1-r)
        # Two histories with final total 200. Compute the extrema directly.
        def read(d, s):
            x, y = flow((200-s+d)/2, (200-s-d)/2, s, r)
            return x-y

        separate = read(-B, 1)-e > read(B, -1)+e
        assert separate == (Q(1, 4) < r < Q(1, 3))
        if not separate:
            d = min(B, Q(1))
            assert abs(read(-d, 1)) <= e and abs(read(d, -1)) <= e
        for signs in product((-1, 1), repeat=5):
            x = y = Q(100)
            for s in signs:
                x, y = flow(x, y, s, r)
                assert abs(x-y) <= B
                if separate:
                    assert s*(x-y) > e

    cases = 0
    for n, levels, replace in product(range(1, 7), range(1, 5), (False, True)):
        offers = [-1, 1]*n
        rows = []
        for i, j, level in product(range(2*n), range(2*n), range(levels)):
            if not replace and i == j:
                continue
            s, t = offers[i], offers[j]
            total = 10+2*level
            # Evaluate the sign gate for both extreme previous imbalances
            # and both extreme errors. The same gate works for all of them.
            for d, z in product((Q(-3, 7), Q(3, 7)), (-e, e)):
                x, y = flow((total+d)/2, (total-d)/2, s, Q(3, 10))
                assert (x-y+z < 0) == (s < 0)
            rows.append((total+s, s, t))
        stock = optimum((x, t) for x, s, t in rows)
        sign = sum(t for x, s, t in rows if s < 0)
        assert sign == optimum(((x, s), t) for x, s, t in rows)
        expected = Q(0) if replace else Q(levels-1, 2*levels*(2*n-1))
        assert Q(sign-stock, len(rows)) == expected
        cases += 1
    print("120 mixing settings, 3840 histories and", cases, "inventory comparisons passed")


if __name__ == "__main__":
    check()
