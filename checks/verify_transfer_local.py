"""Exact local queue checks. Run without Python optimization."""
from random import Random
from verify_transfer_patterns import cols

N = len(cols)
jobs = [[j for j, sign in enumerate(col) if sign < 0] for col in cols]
assert N == 115 and all(len(row) == 58 for row in jobs)


def sweep(state):
    work = [0]*116
    seen = set()
    after = []
    for i, r in enumerate(state):
        # Read the queue only when actually requesting.
        wait = sum(work[j] for j in jobs[r])
        clash = wait > 29*i + 14
        assert clash == (r in seen)
        assert (wait-14 > 29*i+14) == (wait+14 > 29*i+14) == clash
        after.append((r+clash) % N)
        seen.add(r)
        for j in jobs[r]:
            work[j] += 1
    assert set(after) >= seen
    assert sum(work) == N*58
    # Largest prefix deficit over every ordering, net margin one.
    deficit = sum(max(0, 2*w-N-1) for w in work)
    assert deficit <= 58*114
    return after, deficit


def run(state):
    for t in range(115):
        after, deficit = sweep(state)
        if after == state:
            assert len(set(state)) == N and deficit == 0
            return t
        state = after
    raise AssertionError("did not settle")


assert sweep([0]*N)[1] == 6612
assert run([114]*N) == 114
assert run(list(range(N))) == 0
rng = Random(115)
times = [run([rng.randrange(N) for _ in range(N)]) for _ in range(40)]
print("seeded min/max sweeps", min(times), max(times))
# All ordered single substitutions in the canonical assignment.
# One surplus advances to the unique vacancy, wrapping if necessary.
for vacant in range(N):
    for repeated in range(N):
        if repeated == vacant:
            continue
        state = list(range(N))
        state[vacant] = repeated
        after, _ = sweep(state)
        assert after.count(repeated) == 1
        assert after.count((repeated+1)%N) == 1 + ((repeated+1)%N != vacant)
print("13110 one-step faults checked, sharp reserve 6612 at unit margin")
