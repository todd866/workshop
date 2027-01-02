"""Finite lower bound using only rational enclosures of the interference score."""
from bisect import bisect_right
from itertools import product
from fractions import Fraction as F

grid = list(product(range(-52,53), repeat=2))
disk = [(x,y) for x,y in grid if 4*x*x+4*y*y-7*x*y < 40]
scale = 10**10


def wrap(z):
    return (z+F(105,2))%105-F(105,2)


def bounds(x,y):
    a,b = F(y),F(x)
    low = high = 0
    for _ in range(6):
        z = wrap(a-b)**2
        low += max(F(2,5),1-z/3300)*z
        high += z
        a,b = b,wrap(7*b/4-a)
    q = F(4*x*x+4*y*y-7*x*y,4)
    if low<=133 or q<=40:
        assert F(49,50)*F(5913,1920)*q <= low <= high <= F(425,128)*q
    return low,high


def check():
    scores = {xy:bounds(*xy) for xy in grid}
    lower = sorted(lo for lo,hi in scores.values())
    # Demand a unique winner with every rival lower bound above our upper bound.
    n = len(grid)
    mass = {}
    for xy,(_,hi) in scores.items():
        above = n-bisect_right(lower,hi)
        mass[xy] = scale*400*above**399//n**400
    assert sum(mass.values()) <= scale
    rows = [[mass[a-x,b-y] for a,b in disk] for x,y in disk]
    def update(f):
        out = []
        for row in rows:
            p = sum(x*y for x,y in zip(row,f))//scale
            out.append(19*p*(2*scale-p)//(20*scale))
        return out

    f = [scale]*len(disk)
    for _ in range(60):
        f = update(f)
    seed = [99*x//100 for x in f]
    assert all(x<=y for x,y in zip(seed,update(seed)))
    assert sum(seed)*100 > 3*scale*len(disk)
    print(n, "phase pairs,",len(disk),"states, subsolution certified")


if __name__ == "__main__":
    check()
