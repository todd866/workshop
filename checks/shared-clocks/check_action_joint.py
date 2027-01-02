"""Exact integer witnesses for the stationary reference bound."""
from collections import Counter, defaultdict
from itertools import product


def balanced(rows, m, g):
    for a in range(g):
        counts = defaultdict(Counter)
        for row in rows:
            counts[row[:a]+row[a+1:]][row[a] % m] += 1
        if any(len(v) != m or len(set(v.values())) != 1 for v in counts.values()):
            return False
    return True


def test(m, g):
    cube = list(product(range(m), repeat=g))
    span = g*(m-1)
    hist = Counter(span-sum(row) for row in cube)
    poly = Counter({0: 1})
    for _ in range(g):
        poly = sum((Counter({k+j: v for k,v in poly.items()}) for j in range(m)), Counter())
    assert poly == hist and balanced(cube,m,g)
    # Translated cubes mixed with unequal multiplicities retain fibre balance.
    mix = cube*2 + [tuple(x+1 for x in row) for row in cube]
    assert balanced(mix,m,g)
    assert Counter(map(sum,mix)) == Counter({k: 2*v for k,v in poly.items()}) + Counter(
        {k+g: v for k,v in poly.items()})
    # Preserve every joint residue but confine sums to m consecutive integers.
    folded = [(row[0] + m*((span-sum(row))//m),)+row[1:] for row in cube]
    assert [tuple(x % m for x in row) for row in folded] == cube
    assert max(map(sum,folded))-min(map(sum,folded)) == m-1
    assert not balanced(folded,m,g)
    return len(cube)


if __name__ == "__main__":
    sizes = [test(m,g) for g in range(2,6) for m in range(2,8)]
    print(len(sizes), "parameter pairs,", sum(sizes), "joint labels")
    print("four binary readers", sorted(Counter(map(sum,product(range(2),repeat=4))).items()))
