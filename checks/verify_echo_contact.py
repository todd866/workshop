"""Local urn learning. Evaluate mixed policies on all signal and noise outcomes."""
from collections import defaultdict
from random import Random
from statistics import mean
from verify_echo_return import outcomes

ACTIONS = (-1, 0, 2)
SIZE = 4
SEEDS = range(12)


def draw(urn, rng):
    ticket = rng.randrange(sum(urn))
    for i, weight in enumerate(urn):
        if ticket < weight:
            return i
        ticket -= weight
    raise AssertionError


def learn(rows, seed, steps, reward_sender=True):
    rng = Random(seed)
    send = [defaultdict(lambda: [1, 1]) for _ in range(SIZE)]
    read = [defaultdict(lambda: [1, 1, 1]) for _ in range(SIZE)]
    for x, y, _ in rng.choices(rows, weights=[w for _, _, w in rows], k=steps):
        sender = send[rng.randrange(SIZE)][x[3]]
        label = draw(sender, rng)
        reader = read[rng.randrange(SIZE)][x[:3], label]
        act = draw(reader, rng)
        if ACTIONS[act] == y:
            reader[act] += 1
            if reward_sender:
                sender[label] += 1

    def prob(group, key, j):
        return mean(table[key][j]/sum(table[key]) for table in group)

    return ({x[3]: prob(send, x[3], 0) for x, _, _ in rows},
            {(x[:3], y): tuple(prob(read, (x[:3], b), ACTIONS.index(y)) for b in (0, 1))
             for x, y, _ in rows})


def score(rows, send, read):
    direct = flipped = blind = 0
    for x, y, mass in rows:
        p = send[x[3]]
        u, v = read[x[:3], y]
        direct += mass*(p*u+(1-p)*v)
        flipped += mass*((1-p)*u+p*v)
        blind += mass*(u+v)/2
    assert abs(direct+flipped-2*blind) < 1e-7
    total = sum(w for _, _, w in rows)
    return direct/total, flipped/total, blind/total


def ceiling(rows, depth):
    counts = defaultdict(lambda: [0, 0, 0])
    for x, y, w in rows:
        counts[x[:depth]][ACTIONS.index(y)] += w
    return sum(max(a) for a in counts.values())/sum(w for _, _, w in rows)


if __name__ == "__main__":
    for k in (3, 4):
        rows = list(outcomes(4, k))
        print('channel', k, 'best short/full', ceiling(rows, 3), ceiling(rows, 4))
        for steps in (3000, 60000):
            groups = [learn(rows, s, steps) for s in SEEDS]
            home = [score(rows, *g) for g in groups]
            away = [score(rows, a, d) for i, (a, _) in enumerate(groups)
                    for j, (_, d) in enumerate(groups) if i != j]
            control = [score(rows, *learn(rows, s, steps, False))[0] for s in SEEDS]
            print(steps, 'home, flipped, blind, frozen sender, away, oracle relabel, beats short')
            print(*[round(v, 5) for v in (
                *(mean(z) for z in zip(*home)), mean(control), mean(x[0] for x in away),
                mean(max(x[:2]) for x in away))], sum(x[0] > ceiling(rows, 3) for x in home))
