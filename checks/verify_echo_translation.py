"""Score learning from a common flag, including the first unfamiliar encounter."""
from statistics import mean
from verify_echo_contact import SEEDS, learn, score, outcomes, ceiling


def repair(u, v, s, f, e):
    # Probability of reported failure in each relative orientation.
    a, b = (e*x+(1-e)*(1-x) for x in (u, v))
    d = 1-s+s*f*(a+b)
    p = ((1-s)/2+s*f*b)/d
    assert abs(p-((1-s)/2+s*(p*(1-f*a)+(1-p)*f*b))) < 1e-12
    value = p*u+(1-p)*v
    assert abs(value-(u+v)/2-s*f*(1-2*e)*(u-v)**2/(2*d)) < 1e-12
    return value


if __name__ == "__main__":
    for k in (3, 4):
        rows = list(outcomes(4, k))
        groups = [learn(rows, seed, 60000) for seed in SEEDS]
        pairs = [score(rows, a, d)[:2] for i, (a, _) in enumerate(groups)
                 for j, (_, d) in enumerate(groups) if i != j]
        base = ceiling(rows, 3)
        print('K', k, 'pairs', len(pairs), 'short', base, 'direct', mean(u for u, v in pairs))

        def average(n, f, e):
            return mean(repair(u, v, 1-1/n, f, e) for u, v in pairs)

        for n in (1, 2, 5, 10, 50, 1000):
            print(n, *[round(average(n, f, e), 6) for f, e in
                       [(0, 0), (.5, 0), (1, 0), (.5, .1), (.5, .5), (.5, .7)]])
        for f, e in ((.5, 0), (1, 0), (.5, .1)):
            first = next((n for n in range(1, 1001) if average(n, f, e) > base), None)
            print('first', f, e, first)
