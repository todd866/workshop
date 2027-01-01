"""Score candidate roles from actual prior queue loads over the 116 messages."""
from random import Random
from verify_transfer_patterns import cols, patterns

N = len(cols)
jobs = [tuple(i for i,x in enumerate(col) if x < 0) for col in cols]
# Compute overlap directly, without using the theoretical 29/58 formula.
overlap = [[sum(col[j] < 0 for j in requests) for col in cols] for requests in jobs]


def update(old):
    costs = [0]*N
    new = []
    for i,role in enumerate(old):
        minimum = min(costs)
        assert minimum == 29*i
        new.append(role if costs[role] == minimum else costs.index(minimum))
        # Each earlier family contributes one unit of waiting in its busy rounds.
        costs = [c+delay for c,delay in zip(costs,overlap[role])]
    return new


def settle(state):
    for t in range(N):
        assert len(set(state[:t+1])) == t+1
        changed = update(state)
        if changed == state:
            assert sorted(state) == list(range(N))
            assert all(sum(row[i] for i in state) >= -1 for row in patterns)
            return t
        state = changed
    raise AssertionError("did not settle")


assert settle([0]*N) == 114
assert settle(list(range(N))) == 0
rng = Random(115)
runs = [settle([rng.randrange(N) for _ in range(N)]) for _ in range(40)]
print("40 seeded starts, min/max sweeps",min(runs),max(runs))
# Equal priority, with each other requester charging half a unit.
# Scores are doubled to avoid fractions. Common tie-breaking preserves symmetry.
state = [0]*N
for _ in range(2):
    costs = [sum(row[r] for r in state) for row in overlap]
    state = [min(range(N),key=lambda j: costs[j]-overlap[j][r]) for r in state]
    assert len(set(state)) == 1
assert state == [0]*N
print("fixed order converged, equal-priority synchronous control cycles")
# One changed role, opposite ends of the same initial permutation.
initial = [N-1]+list(range(N-1))
assert settle(initial) == 0
assert settle([0]+initial[1:]) == 114
assert settle(initial[:-1]+[0]) == 1
print("one substitution, first vs last priority: 114 vs 1 sweeps")
