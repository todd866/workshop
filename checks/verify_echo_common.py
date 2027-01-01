"""Matched pair laws, different three-way couplings. Exact counts and path weights."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from verify_echo_warning import detect_rate
from verify_echo_collision import response, score, cutoff, baseline, states, D, H


def law(q, t):
    # Original, new register, source from which the comparison tag is encoded.
    assert 0 <= 2*t <= q and q+t <= 1
    weights = {1: (1-q-t)/5, 2: t/20, 3: (q-2*t)/60}
    joint = {abc: weights[len(set(abc))] for abc in product(range(5), repeat=3)}
    assert sum(joint.values()) == 1
    pairs = []
    for i, j in combinations(range(3), 2):
        pair = Counter()
        for key, p in joint.items():
            pair[key[i], key[j]] += p
        assert all(v == ((1-q)/5 if a == b else q/20) for (a, b), v in pair.items())
        pairs.append(pair)
    return joint, pairs


def events(joint, tag):
    out = Counter()
    for (x, y, z), p in joint.items():
        for labels in permutations(tag):
            alarm = labels[y] != labels[z]
            out[y != x, alarm] += p/120
    return out


if __name__ == '__main__':
    plain, budgets = baseline()
    q = F(2, 25)
    # Full observations of both post-contact labels, one contact only.
    # Cross-score the optimal tie conventions on all laws.
    for ratio in (F(0), F(1, 5), F(1, 4), F(1, 2)):
        joint, _ = law(q, ratio*q)
        hits = [0, 0]
        optimum = 0
        for y, z in product(range(5), repeat=2):
            absent = next(x for x in range(5) if x not in (y, z))
            hits[0] += joint[y, y, z]
            hits[1] += joint[y if y == z else absent, y, z]
            optimum += max(joint[x, y, z] for x in range(5))
        assert hits == [1-q, 1-q-ratio*q+(q-2*ratio*q)/3]
        assert optimum == max(hits)
        print('decoder', ratio, hits, optimum)
    for tag in ('00011', '00112', '01234'):
        d = detect_rate(tag)
        previous = None
        for ratio in (F(0), F(1, 4), F(1, 2)):
            t = ratio*q
            joint, pairs = law(q, t)
            assert pairs == law(q, F(0))[1]
            ev = events(joint, tag)
            assert ev[False, True] == d*t and ev[True, True] == d*(q-t)
            assert ev[True, False] == q*(1-d)+d*t
            # Translate to equivalent swap parameters. The actual contact
            # law remains the triple above, even when the equivalent rate varies.
            factor = 1+d*ratio
            table = response(plain, False, d/factor)
            vals = {s: score(table[s], F(5, 4)*q*factor) for s in states}
            worst = min((vals[s]-budgets[2][s], s) for s in states)
            print(tag, ratio, 'wins', sum(vals[s] > budgets[2][s] for s in states),
                  'worst', worst[1], float(worst[0]/D**H),
                  'unanimous', float(vals[12, 0, 0, 0, 0]/D**H),
                  'declines', sum(vals[s] < previous[s] for s in states) if previous else '-')
            if previous is not None:
                assert all(vals[s] < previous[s] for s in states)
            if tag == '00112':
                assert (worst[0] > 0) == (ratio == 0)
            previous = vals
            lo, hi, s = cutoff(table, budgets[2])
            print('actual change cutoff', float(F(4*lo, 5*10**7)/factor),
                  float(F(4*hi, 5*10**7)/factor), s)
