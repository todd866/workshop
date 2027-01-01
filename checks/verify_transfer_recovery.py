"""Two distinct cues per recovery window. Enumerate all unordered pairs."""
from itertools import combinations
from collections import Counter
from verify_transfer_congestion import base, two, many, loads, wait


def assess(name, users):
    x = loads(users)
    active = [{i for i, row in enumerate(users) if j in row} for j in range(116)]
    hits = Counter(len(a & b) for a, b in combinations(active, 2))
    assert sum(hits.values()) == 6670
    assert sum(k*v for k,v in hits.items()) == 115*1653
    loss = sum(max(k-29,0)*v for k,v in hits.items())
    print(name, wait(x), "max, bad pairs, spill",max(hits),
          sum(v for k,v in hits.items() if k>29),loss)
    # Count ordered user pairs against ordered distinct cue pairs.
    if sorted(x) == [57]*58+[58]*58:
        overlaps = [len(a & b) for a in users for b in users]
        assert sum(overlaps) == 58*(57**2+58**2)
        assert sum(t*(t-1) for t in overlaps) == 2*sum(k*k*v for k,v in hits.items())
        if max(hits) <= 29:
            sizes = Counter(map(frozenset, users))
            assert overlaps.count(58) == sum(c*c for c in sizes.values()) <= 327
            assert max(sizes.values()) <= 4 and len(sizes) >= 42
    return wait(x), max(hits), loss


assert assess("original", base) == (190095,29,0)
assert assess("opposites",two)[1] == 58
assert assess("shuffled",many)[1] > 29
# Fill the vacant cue with the complement of any occupied cue.
# Each selected user gives up a different request.
vacant = loads(base).index(0)

def repair(anchor):
    users = [set(row) for row in base]
    used = set()
    for row in users:
        if anchor in row:
            continue
        source = min(row-used)
        used.add(source)
        row.remove(source)
        row.add(vacant)
    assert len(used) == 57
    assert sorted(loads(users)) == [57]*58+[58]*58
    assert len(set(map(frozenset,users))) == 115
    return users


for anchor in range(116):
    if anchor == vacant:
        continue
    users = repair(anchor)
    masks = [sum((j in row)<<i for i,row in enumerate(users)) for j in range(116)]
    assert max((x&y).bit_count() for x,y in combinations(masks,2)) == 29
assert assess("complement",users) == (188442,29,0)
print("all 115 anchors checked")
