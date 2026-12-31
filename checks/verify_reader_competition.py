"""Exact payoff comparisons under random encounters and finite startup."""
from fractions import Fraction as F


def reset(x):
    for _ in range(4):
        x = (x + F(1, 129))/2
    return x


def round_values(x):
    wrong = (1-x)/22 + 21*x/22
    y = reset(wrong)
    return y, 6-12*wrong, 5+7*(wrong-y)


x = F(153, 14276)
y, receipts, bill = round_values(x)
assert x == y
c = F(2, 3)
root = F(125, 17984)


def payoff(reader, p, cross):
    income, cost = (receipts, bill) if reader else (6, 4)
    total = 0
    for other, prob in [(True, p), (False, 1-p)]:
        overlap = c if reader == other else cross
        total += prob * (overlap*(income*F(1, 2)-cost)
                         + (1-overlap)*(income-cost))
    return total


for p in [F(k, 1000) for k in range(1001)] + [root]:
    diff = payoff(True, p, 0) - payoff(False, p, 0)
    assert diff == F(13488, 3569)*(root-p)
    nxt = p + p*(1-p)*diff/4
    if p not in (0, root, 1):
        assert min(p, root) < nxt < max(p, root)
    assert payoff(True, p, c) < payoff(False, p, c)
    assert (payoff(False, 0, p) < payoff(True, 0, p)) == (12700*p < 125)
assert payoff(True, 0, F(125, 12700)) == payoff(False, 0, F(125, 12700))

# A single entrant in a large resident population. Resident surplus is zero.
warm = reset(F(1, 2))
cost = 1 + 7*(F(1, 2)-warm)
balance = -cost
x = warm
for t in range(1, 181):
    x, income, charge = round_values(x)
    assert F(54, 5)+balance >= charge
    balance += income-charge
    assert balance == t*F(375, 14276)-cost-F(1485, 83)*(warm-x)
    assert (balance > 0) == (t == 180)
print('Interior share', root, 'first cumulative gain', t, float(balance))
