"""Exact foraging-reward analysis for finite-slot observation plans."""
from functools import cache
from verify_transfer_valley import (
    F, UNIT_COST, cost_factor, examples, levels, mix, path, prefix, prior, regimes,
    response, score22, vertices,
)

MAX_DEPTH = max(levels)
assert MAX_DEPTH == 6

# Exact probability that the first n observed slots are all empty (n = 0..6).
p0 = [sum((prior[x] * prefix(n, 0, x) for x in levels), F(0)) for n in range(MAX_DEPTH + 1)]
assert p0[0] == 1 and p0[5] == p0[6] == 0

# Blind-search trees B[d]: always share, stop on first full slot, max depth d = 0..6.
B = [0]
for _ in range(MAX_DEPTH):
    B.append((B[-1], 0))
t0, t1, t2, t3 = path
assert (t0, t1, t2) == tuple(B[:3]) and t3 == (((1, 0), 0), 0)


@cache
def hit(t, n=0, k=0):
    """Probability that at least one observed slot is full before stopping."""
    if isinstance(t, int):
        return sum((prior[x] * prefix(n, k, x) for x in levels), F(0)) if k else F(0)
    return hit(t[0], n + 1, k) + hit(t[1], n + 1, k + 1)


def spine_depth(t):
    d = 0
    while not isinstance(t, int):
        t = t[0]
        d += 1
    return d


# Precompute exact (refusal profile, expected probes, hit prob) for all 1446 depth<=3 plans and B[0..6].
u_map, probe_map, hit_map = {}, {}, {}
for t in vertices | set(B):
    u, probes = response(t)
    u_map[t] = dict(zip(levels, u))
    probe_map[t] = probes
    hit_map[t] = hit(t)
    assert hit_map[t] == 1 - p0[spine_depth(t)]

blind_hit = [1 - p0[d] for d in range(MAX_DEPTH + 1)]
blind_probes = [sum(p0[:d], F(0)) for d in range(MAX_DEPTH + 1)]
for d in range(MAX_DEPTH + 1):
    assert hit_map[B[d]] == blind_hit[d] and probe_map[B[d]] == blind_probes[d]
    assert all(v == 0 for v in u_map[B[d]].values())
assert all(probe_map[t] >= blind_probes[spine_depth(t)] for t in vertices)

for decay, reward in [(F(1), 10), (F(2,3), 13)]:
    # Expected revenue per unit initial packet value at each cutoff.
    revenue = [sum((decay**j*(p0[j]-p0[j+1]) for j in range(d)), F(0))
               for d in range(7)]
    steps = [UNIT_COST*p0[j]/(revenue[j+1]-revenue[j]) for j in range(5)]
    print("decay", decay, "step prices", [float(x) for x in steps])
    if decay == 1:
        assert steps[2] < max(steps[:2]) < reward
    else:
        assert steps[0] < steps[1] < reward < steps[2] < steps[3] < steps[4]
    blind = [reward*r-UNIT_COST*c for r,c in zip(revenue,blind_probes)]
    print("blind", [round(float(v),5) for v in blind])
    for matrix in examples:
        M = {xy: mix(w) for xy,w in matrix.items()}
        for label, h in regimes:
            net = {t: score22(M,h,u_map[t])/cost_factor - UNIT_COST*probe_map[t]
                   + reward*revenue[spine_depth(t)] for t in vertices}
            gains = [net[b]-net[a] for a,b in zip(path,path[1:])]
            print(label, "increments", [round(float(x),5) for x in gains],
                  "margin", float(net[t3]-max(blind)), "winners",
                  max(net,key=net.get))
            if label == "linked":
                assert min(gains) > 0 and net[t3] > max(blind)
                assert net[t3] == max(net.values())
                if decay < 1:
                    assert blind[2] == max(blind) and blind[3] < blind[2]
                    exchange = net[t3] - blind[3]
                    assert exchange > UNIT_COST*p0[2]
            else:
                assert max(net.values()) <= max(blind)
