"""Uniformly relabel a fixed partition before each bath contact."""
from fractions import Fraction as F
from itertools import permutations, product
from math import log
from verify_echo_collision import baseline, response, score, states, cutoff


def detect_rate(tag):
    perms = list(permutations(tag))
    counts = {sum(t[i] != t[j] for t in perms)
              for i, j in product(range(5), repeat=2) if i != j}
    assert len(counts) == 1
    return F(counts.pop(), len(perms))


if __name__ == '__main__':
    plain, ceilings = baseline()
    assert max(detect_rate(t) for t in product(range(2), repeat=5)) == F(3, 5)
    for tag in ('00000', '00001', '00011', '00012', '00112', '00123', '01234', 'control'):
        flag = tag == 'control'
        d = 0 if flag else detect_rate(tag)
        table = response(plain, flag, d)
        p = F(1, 10) if flag else F(4, 50)*d
        cost = -8*(float(p)*log(float(p))+float(1-p)*log(float(1-p))) if p else 0
        print(tag, d, 'alarm', p, 'reset', round(cost, 6))
        for n, budget in ceilings.items():
            print(n, cutoff(table, budget),
                  'wins at 10%', sum(score(table[s], F(1, 10)) > budget[s] for s in states))
