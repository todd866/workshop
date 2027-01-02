"""Exact 22*potential check for stock-correlated fractional fee burden at r = 1."""
from verify_transfer_repertoire import (
    F, dist, examples, group, intercept, levels, mix, policies, posterior, stats, weight,
)


full = tuple(levels)
total_w = sum(weight.values(), F(0))
prior = {x: weight[x] / total_w for x in levels}
assert sum(prior.values(), F(0)) == 1

# Exact joint pair law P(X_0=x, X_k=y). Note: verify_transfer_repertoire.joint(x, y)
# computes p first but returns (a, b, c, d, e, f, g) with f = (22*p - a - b)/20,
# so the true joint probability is p = (a + b + 20*f)/22 (not a = joint(x, y)[0]).
pp = {}
for x in levels:
    for y in levels:
        p = sum((prob * s.count(x) * (s.count(y) - int(x == y)) / (22 * 21)
                 for s, prob in dist.items()), F(0))
        a, b, _, _, _, f, _ = stats[x, y]
        assert p == (a + b + 20 * f) / 22
        pp[x, y] = p
    assert sum((pp[x, y] for y in levels), F(0)) == prior[x]
assert all(pp[x, y] == pp[y, x] for x in levels for y in levels)

fee = {x: F(2500 * 4, x) for x in levels}
other_fee = {x: sum((pp[x, y] / prior[x] * fee[y] for y in levels), F(0)) for x in levels}
mean_fee = sum((prior[x] * fee[x] for x in levels), F(0))
assert sum((prior[x] * other_fee[x] for x in levels), F(0)) == mean_fee


def make_intercepts(init_fee, partner_fee):
    h, g = {}, {}
    for x in levels:
        z = posterior[x]
        priv = init_fee[x] - F(2772, 20) * (21 - z)
        grp = (init_fee[x] + partner_fee[x] - F(12672, 20) * (21 - z)) / 22
        h[x] = prior[x] * mix((priv, grp))
        g[x] = prior[x] * grp
    return h, g


h_base, g_base = make_intercepts(dict.fromkeys(levels, F(2500)), dict.fromkeys(levels, F(2500)))
assert all(h_base[x] == intercept(x) and g_base[x] == group(x) for x in levels)

h_corr, g_corr = make_intercepts(fee, other_fee)
h_indep, g_indep = make_intercepts(dict.fromkeys(levels, mean_fee), dict.fromkeys(levels, mean_fee))
assert sum(h_corr.values(), F(0)) == sum(h_indep.values(), F(0))
assert sum(g_corr.values(), F(0)) == sum(g_indep.values(), F(0))


def vec(s):
    return {x: F(int(x in s)) for x in levels}


def score22(M, h, u):
    lin = sum((h[x] * u[x] for x in levels), F(0))
    quad = sum((M[x, y] * u[x] * u[y] for x in levels for y in levels), F(0))
    return 22 * (lin + F(1, 2) * quad)


cost_factor = 1 + 21 * F(38, 100)
for matrix in examples:
    M = {xy: mix(w) for xy, w in matrix.items()}
    assert 11 * sum(M.values()) > 0
    def scores(h):
        return {s: score22(M, h, vec(s)) for s in policies}
    corr, redraw = scores(h_corr), scores(h_indep)
    assert corr[full] == redraw[full] and corr[()] == redraw[()] == 0
    for label, table in (("linked", corr), ("redraw", redraw)):
        best = max(policies[1:-1], key=table.get)
        room = (table[best] - max(0, table[full])) / cost_factor
        print(label, best, "cost ceiling", float(room), "best overall", max(table, key=table.get))

    # Match the constant rules by solving for the mean endpoint fee.
    zero = dict.fromkeys(levels, F(0))
    free = scores(make_intercepts(zero, zero)[0])
    scale = -free[full] / (corr[full] - free[full])
    assert 0 < scale < 1 and scale * mean_fee == F(46761, 20)
    print("neutral mean fee", float(scale * mean_fee))
    for label, table in (("linked", corr), ("redraw", redraw)):
        neutral = {s: free[s] + scale * (table[s] - free[s]) for s in policies}
        assert neutral[()] == neutral[full] == 0
        for t in policies[1:-1]:
            assert 0 < table[t] - free[t] < table[full] - free[full]
            if label == "redraw":
                assert neutral[t] < 0
        s = max(neutral, key=neutral.get)
        print(label, s, "neutral margin", float(neutral[s] / cost_factor))
        for factor in (F(9,10), F(1), F(11,10)):
            vals = {t: free[t] + factor * (neutral[t] - free[t]) for t in policies}
            t = max(policies[1:-1], key=vals.get)
            if factor <= 1 and label == "linked":
                assert t == (2,) and vals[t] > 79 * cost_factor
                assert all(vals[t] > vals[j] for j in policies if j != t)
            else:
                assert vals[t] < max(0, vals[full])
            print(float(factor), t, float((vals[t] - max(0, vals[full])) / cost_factor))
