"""A finite reserve and a rare member surrounded by unconditional sharers."""
from math import lcm

from verify_transfer_foraging import F, p0, regimes, levels, prefix, cost_factor

# Rare-member payoff is linear in its refusal profile. Each terminal
# history can choose its reply independently of the cash transition.
for label, h in regimes:
    miss = [22 * sum(h[x]*prefix(j, 0, x) for x in levels) / cost_factor
            for j in range(4)]
    hit = [a-b for a,b in zip(miss,miss[1:])]
    assert max(hit) < 0 and max(miss[:3]) < 0
    assert (miss[3] > 0) == (label == "linked")
    print(label, "miss contributions", list(map(float,miss)), "hit", list(map(float,hit)))
    print("maxima", [float(sum(max(0,v) for v in hit[:d]+[miss[d]]))
                     for d in (1,2,3)])

COST, R, CAP, HORIZON = 45, 117, 270, 100
HITS = tuple(int(R * F(2, 3) ** j) for j in range(3))
assert HITS == (117, 78, 52)

D = lcm(*(p.denominator for p in p0[:4]))
TRANS = {}
for d in (1, 2, 3):
    probs = [p0[k - 1] - p0[k] for k in range(1, d + 1)] + [p0[d]]
    deltas = [HITS[k - 1] - COST * k for k in range(1, d + 1)] + [-COST * d]
    assert sum(probs, F(0)) == 1 and all((q * D).denominator == 1 and q >= 0 for q in probs)
    TRANS[d] = tuple((int(q * D), delta) for q, delta in zip(probs, deltas))


def step_q(v, scale, b, d):
    assert b >= COST * d
    return (scale if d == 3 else 0) + sum(
        w * v[min(CAP, b + delta)] for w, delta in TRANS[d]
    )


def eval_policy(choose):
    v, scale = [0] * (CAP + 1), 1
    for _ in range(HORIZON):
        scale *= D
        v = [0 if b < COST else step_q(v, scale, b, choose(b)) for b in range(CAP + 1)]
    return v, scale


def solve_opt():
    v, scale, pol = [0] * (CAP + 1), 1, {}
    for t in range(1, HORIZON + 1):
        scale *= D
        nv, act = [0] * (CAP + 1), [()] * (CAP + 1)
        for b in range(COST, CAP + 1):
            qs = [(d, step_q(v, scale, b, d)) for d in (1, 2, 3) if b >= COST * d]
            best = max(q for _, q in qs)
            nv[b] = best
            act[b] = tuple(d for d, q in qs if q == best)
        v = nv
        pol[t] = act
    return v, scale, pol


def bands(act):
    out, lo = [], 0
    for b in range(1, len(act)):
        if act[b] != act[lo]:
            out.append((lo, b - 1, act[lo]))
            lo = b
    return out + [(lo, len(act) - 1, act[lo])]


fmt = lambda a: "absorb" if not a else "/".join(map(str, a))

opt, scale, pol = solve_opt()
assert scale == D ** HORIZON
assert bands(pol[1]) == [(0, 44, ()), (45, 89, (1,)), (90, 134, (1, 2)), (135, 270, (3,))]

policies = {
    "threshold": lambda b: 3 if b >= 173 else 1,
    "greedy": lambda b: min(3, b // COST),
    "recharge1": lambda b: 3 if b == CAP else 1,
    "recharge2": lambda b: 3 if b == CAP else min(2, b // COST),
}
vals = {name: eval_policy(fn)[0] for name, fn in policies.items()}
vals["optimum"] = opt
assert all(opt[b] >= v[b] for v in vals.values() for b in range(CAP + 1))

print(f"D={D} horizon={HORIZON} cap={CAP} scale=D^{HORIZON}")
for name, v in vals.items():
    print(f"{name:10s} V({CAP})={v[CAP] / scale:.8f} gap={(opt[CAP] - v[CAP]) / scale:.8f}")
for t in (HORIZON, 1):
    print(f"horizon {t} bands:", [(f"{lo}..{hi}", fmt(a)) for lo, hi, a in bands(pol[t])])

# Independent forward accounting for the optimal policy from a full reserve.
mass = {CAP: 1}
total = 0
for remaining in range(HORIZON, 0, -1):
    nxt = {}
    total *= D
    for b, m in mass.items():
        if b < COST:
            nxt[b] = nxt.get(b, 0) + m*D
            continue
        d = pol[remaining][b][0]
        if d == 3:
            total += m*D
        for j in range(d+1):
            count = min(j+1,d)
            prob = p0[d] if j == d else p0[j]-p0[j+1]
            cash = b-COST*count + (0 if j == d else HITS[j])
            assert cash >= 0
            dest = min(CAP,cash)
            nxt[dest] = nxt.get(dest,0) + m*int(prob*D)
    mass = nxt
assert total == opt[CAP] and sum(mass.values()) == scale
assert opt[CAP] > vals["greedy"][CAP]
assert pol[100][152] == (3,) and pol[100][153] == (1,) and pol[100][173] == (3,)
print("shutdown by 100", sum(m for b,m in mass.items() if b < COST)/scale)
for t in (10,50,99):
    print(t, bands(pol[t]))
