"""Independent finite-torus control with rounded-down transition masses."""
from collections import Counter
from itertools import product

grid = list(product(range(-52,53), repeat=2))
disk = [(x,y) for x,y in grid if 4*x*x+4*y*y-7*x*y < 40]
scale = 10**10


def check(n):
    # Recover earlier samples from the phase pair at handoff.
    def score(x,y):
        a,b = y,x
        cost = a*a+b*b
        unit = 1
        crossed = False
        for _ in range(n-2):
            raw = 7*b-4*a
            unit *= 4
            half = 105*unit//2
            z = (raw+half)%(2*half)-half
            crossed |= z!=raw
            cost = cost*16+z*z
            a,b = 4*b,z
        q4 = 4*x*x+4*y*y-7*x*y
        if cost<=100*n*unit**2 or q4<=160:
            assert not crossed
            if n%6==0:
                assert n*5913*q4*unit**2 <= cost*480*24
                assert cost*32*24 <= n*425*q4*unit**2
            if n>=74:
                assert abs(60*cost-32*n*q4*unit**2)<=90*q4*unit**2
        return cost
    groups = Counter(score(x,y) for x,y in grid)
    left = len(grid)
    den = left**400
    mass = {}
    # Distribute each minimum score's probability uniformly over its ties.
    for key,count in sorted(groups.items()):
        mass[key] = (left**400-(left-count)**400)*scale//(den*count)
        left -= count
    assert left == 0
    total = sum(count*mass[key] for key,count in groups.items())
    assert scale-len(grid) < total <= scale
    rows = [[mass[score(a-x,b-y)] for a,b in disk] for x,y in disk]
    assert sum(map(sum,rows))*20 > 11*scale*len(disk)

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
    print(n, len(disk), "states, subsolution certified")


if __name__ == "__main__":
    for n in (6,12,74,75):
        check(n)
