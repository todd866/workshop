"""Exact 22*potential check for multi-copy OR-rule detectors at neutral mean fee."""
from verify_transfer_scarcity import (
    F, cost_factor, examples, full, h_corr, h_indep, levels, make_intercepts, mix,
    policies, scale, score22, vec, zero,
)

MAX_N = 24
UNIT_COST = 5
STEP_COST = cost_factor * UNIT_COST
COND_POLICIES = policies[1:-1]
FALSE_ALARMS = (F(0), F(1, 32), F(1, 16))
assert len(COND_POLICIES) == 30

h_zero = make_intercepts(zero, zero)[0]
regimes = (
    ("linked", {x: h_zero[x] + scale * (h_corr[x] - h_zero[x]) for x in levels}),
    ("redraw", {x: h_zero[x] + scale * (h_indep[x] - h_zero[x]) for x in levels}),
)


def profile(s, n, fa):
    """Refusal probabilities for n independent OR-rule copies of trigger set s."""
    hit = 1 - F(1, 2) ** n
    alarm = 1 - (1 - fa) ** n
    return {x: hit if x in s else alarm for x in levels}


def net22(M, h, s, n, fa):
    return score22(M, h, profile(s, n, fa)) - STEP_COST * n


def stepwise_from_zero(seq):
    """Highest copy count reached from n = 0 by strictly improving +1 steps."""
    n = 0
    while n + 1 < len(seq) and seq[n + 1] > seq[n]:
        n += 1
    return n


for idx, matrix in enumerate(examples):
    M = {xy: mix(w) for xy, w in matrix.items()}
    assert all(M[x, x] > 0 for x in levels)

    for label, h in regimes:
        assert score22(M, h, vec(())) == score22(M, h, vec(full)) == 0

        # Since each diagonal is positive, u -> score22(M, h, u) is separately convex on [0, 1]^5, hence <= vmax everywhere.
        vmax = max(score22(M, h, vec(t)) for t in policies)
        if label == "redraw":
            assert vmax == 0
        else:
            assert vmax > 79 * cost_factor

        for fa in FALSE_ALARMS:
            table = {
                s: [net22(M, h, s, n, fa) for n in range(MAX_N + 1)]
                for s in COND_POLICIES
            }
            for seq in table.values():
                assert seq[0] == 0
                for n, val in enumerate(seq):
                    assert val <= vmax - STEP_COST * n

            assert vmax < STEP_COST * (MAX_N + 1)
            best = max(max(seq) for seq in table.values())
            winners = [(s, n) for s, seq in table.items()
                       for n, val in enumerate(seq) if n and val == best]
            print(idx, label, fa, winners, float(best / cost_factor))
            if label == "redraw":
                assert not winners and best == 0
                continue
            if fa <= F(1, 32):
                target = 4 if fa == 0 else 2
                assert winners == [((2,), target)]
                seq = table[(2,)]
                assert stepwise_from_zero(seq) == target
                # One shared draw within each member makes all n>=1
                # behave like a single copy, with higher costs for n>1.
                assert max(table, key=lambda t: table[t][1]) == (2,)
                assert seq[1] > 0
                print("second copy break-even", float(UNIT_COST + (seq[2]-seq[1])/cost_factor))
                higher = {(s,n): v - cost_factor * n / 2
                          for s, seq in table.items() for n,v in enumerate(seq) if n}
                print("cost 5.5", max(higher,key=higher.get))
