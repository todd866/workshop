"""Exact comparison of reusing evidence, fresh validation and fresh decisions."""
from fractions import Fraction as Q
from verify_echo_residual import round_cost
from verify_echo_contrast import law, offset, b


def diagnostic():
    laws = [[Q(i, 250) for i in law(t, False)] for t in (0, 1)]
    signed = [(i-1-offset)/b for i in range(3)]
    for t, probs in enumerate(laws):
        assert sum(p*z for p, z in zip(probs, signed)) == 1-2*t
    results = [round_cost(44, [1]*5, t) for t in (0, 1)]
    den = 2*results[0][2]
    charge = Q(1, 100)
    means = [sum(Q(z*p, r[2]) for (p, _), z in r[1].items()) for r in results]
    assert means[0] > means[1]
    avg = sum(means)/2
    count_var = sum(Q(z, den)*(p-avg)**2 for r in results for (p, _), z in r[1].items())
    prior_var = count_var/(means[0]-means[1])**2
    for count in (124, 125):
        rows = [[r[1][count, c] for c in range(6)] for r in results]
        total = sum(map(sum, rows))
        baseline = int(sum(rows[0]) >= sum(rows[1]))
        truth = fresh = recycled = square = flips = 0
        for t, row in enumerate(rows):
            for c, mass in enumerate(row):
                change = int(2*count+c >= 252)-baseline
                weight = Q(mass, total)
                truth += weight*change*(1-2*t)
                flips += weight*abs(change)
                recycled += weight*change*(Q(2*count+c, 220)-1-offset)/b
                for z, p in zip(signed, laws[t]):
                    fresh += weight*p*change*z
                    square += weight*p*(change*z)**2
        assert truth == fresh
        # The best decision with the old pulse count and a fresh report.
        new = sum(max(sum(rows[t])*laws[t][j] for t in range(2)) for j in range(3))
        new_gain = (new-max(map(sum, rows)))/total
        variance = square-fresh*fresh
        ratio = variance/(truth-charge)**2
        needed = ratio.numerator//ratio.denominator+1
        # Fixed baseline, unknown target prevalence. Compare unconditional net gains.
        net = [sum(Q(z, results[t][2])*((int(2*count+c >= 252)-baseline)*(1-2*t)-charge)
                   for c,z in enumerate(row)) for t,row in enumerate(rows)]
        assert sum(net)/2 == Q(total, den)*(truth-charge)
        boundary = -net[1]/(net[0]-net[1])
        assert 0 < boundary < 1
        pooled_ratio = prior_var/(Q(1, 2)-boundary)**2
        pooled_n = pooled_ratio.numerator//pooled_ratio.denominator+1
        print("prior boundary, ordinary windows", float(boundary), pooled_n)
        for groups in ([2, 3], [5]):
            changed = [round_cost(44, groups, t) for t in (0, 1)]
            shift = sum(Q(z*p, 2*r[2]) for r in changed for (p, _),z in r[1].items())
            actual = sum(Q(z, 2*r[2])*((int(2*p+c >= 252)-baseline)*(1-2*t)-charge)
                         for t,r in enumerate(changed) for (p,c),z in r[1].items() if p == count)
            assert shift == avg
            print(groups, "same mean, net per window", float(actual))
        if count == 125:
            assert recycled < charge < new_gain < truth
        else:
            assert new_gain == 0 and truth < charge
        print('P', count, 'baseline A', baseline, 'frequency', float(Q(total, den)))
        print('truth, recycled, fresh decision, flips, variance, samples',
              *(float(x) for x in (truth, recycled, new_gain, flips, variance)), needed)


if __name__ == '__main__':
    diagnostic()
