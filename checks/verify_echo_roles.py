"""Finite logit populations. Enumerate all count states, check adjacent flows."""
from math import comb, exp, log, isclose
from statistics import mean
from verify_echo_translation import learn, score, outcomes, repair, SEEDS


def stationary(n, a, b, beta):
    logc = [log(comb(n, i)) for i in range(n+1)]
    logs = {(i, j): logc[i]+logc[j]+beta*(a*(i+j)-(a+b)*i*j/n)
            for i in range(n+1) for j in range(n+1)}
    offset = max(logs.values())
    weights = {z: exp(w-offset) for z, w in logs.items()}
    total = sum(weights.values())
    for (i, j), w in logs.items():
        assert isclose(w, logs[j, i], abs_tol=1e-10)
        if i < n:
            advantage = a-(a+b)*j/n
            assert abs(w+log(n-i)+beta*advantage-logs[i+1, j]-log(i+1)) < 1e-9
    m = n//2
    assert abs(logs[m+1, m-1]-logs[m, m]-beta*(a+b)/n+2*log(1+2/n)) < 1e-10
    gap = sum(w*abs(i-j)/n for (i, j), w in weights.items())/total
    flip = sum(w*(i+j)/(2*n) for (i, j), w in weights.items())/total
    return gap, flip


for k in (3, 4):
    rows = list(outcomes(4, k))
    groups = [learn(rows, seed, 60000) for seed in SEEDS]
    pairs = [score(rows, a, d)[:2] for i, (a, _) in enumerate(groups)
             for j, (_, d) in enumerate(groups) if i != j]
    base = mean((u+v)/2 for u, v in pairs)
    solo = mean(repair(u, v, .9, 1, 0) for u, v in pairs)
    g = solo-base
    print('channel', k, 'baseline', base, 'solo', solo, 'critical cost', g/(1-solo))
    for cost in (0, .1, .25, .5, 1):
        a, b = g-cost*(1-solo), g+cost*(1-base)
        assert isclose(a+b, (2+cost)*g)
        for beta in (0, 80, 320):
            gap, flip = stationary(32, a, b, beta)
            if not cost or not beta:
                assert abs(flip-.5) < 1e-10
            print(cost, beta, round(gap, 6), round(flip, 6))
