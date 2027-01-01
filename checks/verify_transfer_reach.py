"""Ring messages carry a priority and a marker flag. Only ranks matter."""
from collections import Counter
from itertools import combinations, permutations
from math import factorial


def ring(order, hops=None):
    n = len(order)-1
    # Last node is the extra marker. Each real node starts with its own key.
    packets = [(v,i == n) for i,v in enumerate(order)]
    largest = packets.copy()
    signs = [-1]*n
    for _ in range(n if hops is None else hops):
        packets = packets[-1:]+packets[:-1]
        for i in range(n):
            key,marker = packets[i]
            if key > largest[i][0]:
                largest[i] = packets[i]
            if not marker and key < order[i]:
                signs[i] *= -1
    return tuple(1 if largest[i][1] else signs[i] for i in range(n))


for n in (3,5,7):
    outcomes = Counter()
    early = 0
    for order in permutations(range(n+1)):
        result = ring(order)
        assert sum(result) == (n if order[-1] == n else -1)
        outcomes[result] += 1
        early += sum(ring(order,n-1)) < -1
    assert early > 0
    assert outcomes[(1,)*n] == factorial(n)
    for i,j in combinations(range(n),2):
        cells = Counter()
        for row,count in outcomes.items():
            cells[row[i],row[j]] += count
        assert len(cells) == 4 and set(cells.values()) == {factorial(n+1)//4}
    print(n, "orders",factorial(n+1),"one hop early failures",early)

# One marker change reaches exactly 58 signs. Real priorities do not change.
keys = list(range(115))
ordinary = ring(keys+[-1])
burst = ring(keys+[115])
assert sum(a != b for a,b in zip(ordinary,burst)) == 58
assert sum(ordinary) == -1 and sum(burst) == 115
print("115 sites, 58 changed signs")
