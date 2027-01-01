"""Move a single request at a time. Compare schedules at equal total cost."""
from random import Random
from itertools import combinations
from verify_transfer_patterns import cols

rng = Random(115)
base = [{j for j, sign in enumerate(col) if sign < 0} for col in cols]


def loads(users):
    assert all(len(req) == 58 for req in users)
    return [sum(j in req for req in users) for j in range(116)]


def wait(x):
    return sum(a*(a-1)//2 for a in x)


def settle(initial, shuffle):
    users = [set(row) for row in initial]
    x = loads(users)
    start = wait(x)
    moves = 0
    while max(x) > min(x)+1:
        a, b = max(x), min(x)
        old, new = x.index(a), x.index(b)
        eligible = [row for row in users if old in row and new not in row]
        row = rng.choice(eligible) if shuffle else eligible[0]
        before = wait(x)
        row.remove(old)
        row.add(new)
        x[old] -= 1
        x[new] += 1
        assert before-wait(x) == (a-1)-b > 0
        moves += 1
    assert loads(users) == x and sorted(x) == [57]*58+[58]*58
    assert wait(x) == 188442 and moves <= start-wait(x)
    overlaps = [len(r & s) for r,s in combinations(users,2)]
    assert sum(overlaps) == wait(x)
    print("moves, schedules, min/max joint requests", moves,
          len(set(map(frozenset,users))), min(overlaps), max(overlaps))
    return users


assert wait(loads(base)) == 115*114*29//2
assert wait(loads(base))-188442 == 1653
settle(base, False)
crowd = [set(range(58)) for _ in range(115)]
two = settle(crowd, False)
assert len(set(map(frozenset,two))) == 2
many = settle(crowd, True)
assert len(set(map(frozenset,many))) == 115
