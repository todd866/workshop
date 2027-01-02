"""Independent finite-torus control with rounded-down transition masses."""
from collections import Counter
from itertools import product

grid = list(product(range(-52,53), repeat=2))
disk = [(x,y) for x,y in grid if 4*x*x+4*y*y-7*x*y < 40]
scale = 10**10


def check(weight):
    def score(x,y):
        return x*x+y*y+weight*(x-y)**2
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
    print(weight, len(disk), "states, subsolution certified")


if __name__ == "__main__":
    for m,n in [(1,0),(0,1),(1,1),(1,-1),(2,1)]:
        counts = Counter((m*x+n*y)%105 for x,y in disk)
        assert 2*max(counts.values()) < 105
    for w in (6,7,8):
        check(w)
