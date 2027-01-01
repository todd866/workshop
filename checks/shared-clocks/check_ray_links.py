"""RayLinks. Exact integer return bounds and checks of selection. Python 3.10+."""
from fractions import Fraction as Q
from math import prod
from pathlib import Path
import sys

from check_ray_flux import SCALE, RANGES, states, neighbors, physical
from itertools import product, combinations
from collections import Counter

ENERGY = Q(14560, 31)
PRICE = Q(7, 2)
H = 640
MU = Q(1, 1000)


def corners(i, j, links):
    groups = (9-i-j, i, j)
    for levels in product(*RANGES):
        weights = [n*q for n, q in zip(groups, levels)]
        total = sum(weights)
        # Each of 9 selectors retains an equal slice or pools it.
        yield tuple(99*(9*links*w + (9-links)*n*total)
                    for w, n in zip(weights, groups)) + (2700*9*total,)


def solve(links, lower):
    edges = {p: list(corners(*p, links)) for p in states(9) if p != (0, 0)}
    v = dict.fromkeys(states(9), 0 if lower else SCALE)
    v[0, 0] = SCALE
    for _ in range(2000):
        w = v.copy()
        for (i, j), ee in edges.items():
            a, b, c = neighbors(v, i, j)
            if lower:
                w[i, j] = min((a*x+b*y+c*z)//d for x, y, z, d in ee)
            else:
                w[i, j] = max((a*x+b*y+c*z+d-1)//d for x, y, z, d in ee)
        if w == v:
            break
        v = w
    else:
        raise AssertionError("failed to converge")
    for (i, j), ee in edges.items():
        a, b, c = neighbors(v, i, j)
        for x, y, z, d in ee:
            gap = a*x+b*y+c*z-v[i, j]*d
            assert gap >= 0 if lower else gap <= 0
    arr = [[v[i, j] for j in range(10-i)] for i in range(10)]
    return arr, Q(99*(2*v[1, 0]+v[0, 1]), 300*SCALE)


def main():
    physical()
    tail = Q(99, 100)**H
    assert tail < Q(17, 10000)
    certs, bounds = [], []
    for k in range(10):
        pair = []
        for lower in (True, False):
            arr, value = solve(k, lower)
            name = ("lo" if lower else "hi")+str(k)
            certs.append("def "+name+" : List (List ℕ) := "+str(arr))
            work = Q(1651 if lower else 1652, 1000)-2*k*PRICE/ENERGY
            pair.append((value-Q(17, 10000) if lower else value)*work)
        bounds.append(pair)
    if "--tables" in sys.argv:
        print("\n".join(certs))
        return
    assert "\n".join(certs) in Path(__file__).with_name("RayLinks.lean").read_text()
    for k, (a, b) in enumerate(bounds):
        print(k, float(a), float(b))
        assert a < b
        assert k == 0 or bounds[k-1][1] < a
    hit = prod(b*MU*(9-k)/(9*(1-b)) for k, (_, b) in enumerate(bounds[:9]))
    print("first nine probability below", float(hit))
    print("minimum surviving nine mean", float(bounds[9][0]*(1-MU)))
    print("net shift", float(5*(bounds[7][0]-bounds[2][1])/(2*(bounds[7][0]+bounds[2][1]))-Q(1, 20)))
    assert bounds[9][0]*(1-MU) > Q(1004, 1000)
    assert bounds[8][1] < 1
    assert hit < Q(51, 10**26)
    # Deliberately round all one-step estimates outwards to the public table.
    b = [(10000*a//1, -((-10000*c)//1)) for a, c in bounds]
    reach = [prod(Q(b[k][1]*(9-k), 9000*(10000-b[k][1]))
                  for k in range(start, 9)) for start in range(10)]
    assert reach[4]+reach[5] < Q(31, 10**11)
    assert reach[3]+reach[6] < Q(151, 10**9)
    for k in range(1, 9):
        for amount in (43, 44):
            loss = Q(k*(9-k), 36)*PRICE/amount
            delta = MU*Q(9-2*k, 9)-(1-MU)*loss
            assert -Q(1, 20) < delta < 0
    # Exhaust all swap masks and match every marginal through order three.
    a = (1,)*4+(0,)*5
    masks = list(product((0, 1), repeat=9))
    def after(mask):
        return tuple(x ^ y for x, y in zip(a, mask))
    for mask in masks:
        assert tuple(x ^ y for x, y in zip(after(mask), mask)) == a
    small = [mask for mask in masks if sum(after(mask)) in (3, 6)]
    assert len(small) == 168
    for order in (1, 2, 3):
        for ix in combinations(range(9), order):
            for family in (masks, small):
                hist = Counter(tuple(mask[i] for i in ix) for mask in family)
                assert len(hist) == 2**order
                assert set(hist.values()) == {len(family)//2**order}
    assert sum(all(after(mask)[:4]) for mask in small) == 10
    survive = Q(4, 1000)
    assert Q(b[9][0], 10000)*(1-MU)*survive-survive**2 > survive
    win = Q(sum(sum(after(mask)) in (0, 9) for mask in masks), len(masks))*survive
    assert win == Q(1, 64000)
    assert win > 50000*(reach[4]+reach[5])
    assert win > 100*(reach[3]+reach[6])
    print("All 129 one-, two- and three-position comparisons passed.")
    print("Independent exchange lower bound", win, "restricted upper", float(reach[3]+reach[6]))


if __name__ == "__main__":
    main()
