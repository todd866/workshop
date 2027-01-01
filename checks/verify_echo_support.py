"""First viable iid batch for a hidden correction choice, with perfect public scores."""
from math import fsum
from statistics import mean
from verify_echo_translation import learn, score, outcomes, repair, SEEDS


def advance(p, x):
    return [a*(1-x)+b*x for a, b in zip(p+[0.], [0.]+p)]


def scan(h, s, cost, delta):
    g = s-h
    d = cost*(1-s)-g
    assert 0 < d < g
    p, q = [1.], [1.]
    previous = -1.
    for n in range(1, 2001):
        p, q = advance(p, s), advance(q, h)
        assert abs(fsum(p)-1)+abs(fsum(q)-1) < 1e-10
        # The binomial likelihood ratio increases in the count.
        cutoff = next((i for i, (x, y) in enumerate(zip(p, q))
                       if (g-d)*x > g*y and x > 1e-200), n+1)
        P, Q = fsum(p[cutoff:]), fsum(q[cutoff:])
        best = fsum(max(0., (g-d)*x-g*y) for x, y in zip(p, q))
        assert abs(best-((g-d)*P-g*Q)) < 1e-12
        margin = delta*best-(1-delta)*d
        assert margin >= previous-1e-12
        if margin > 0:
            cap = delta*g/(1-delta+delta*P)
            assert cap*(P-Q) > d and previous < -1e-12 and margin > 1e-12
            print(delta, n, cutoff, P, Q, d/(P-Q), cap, previous, margin)
            return
        previous = margin
    print(delta, 'no crossing through 2000')


rows = list(outcomes(4, 3))
groups = [learn(rows, seed, 60000) for seed in SEEDS]
pairs = [score(rows, a, d)[:2] for i, (a, _) in enumerate(groups)
         for j, (_, d) in enumerate(groups) if i != j]
H = mean((u+v)/2 for u, v in pairs)
S = mean(repair(u, v, .9, 1, 0) for u, v in pairs)
print(H, S, 'visible cutoff', (.25*(1-S)-(S-H))/(S-H))
for retention in (.8, .9, .95, .99):
    scan(H, S, .25, retention)
