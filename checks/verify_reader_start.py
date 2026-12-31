"""Prepay each bill, then credit the two answers. All amounts are means."""
from fractions import Fraction as F


def reset(x):
    heat = 0
    for _ in range(4):
        outgoing = (x + F(1, 129)) / 2
        heat += 7 * (outgoing - F(1, 129))
        x = outgoing
    return x, heat


def needs(prepared):
    error, spent = F(1, 2), 0
    if prepared:
        error, spent = reset(error)
    for _ in range(64):
        wrong = (1-error)*F(1, 22) + error*F(21, 22)
        error, heat = reset(wrong)
        spent += 5 + heat
        yield spent
        spent -= 2 * 6 * (F(1, 2) - wrong)


cold, warm = [list(needs(p)) for p in (False, True)]
assert all(a-b == 5 for a, b in zip(cold[1:], warm))
assert cold.index(max(cold)) == 2 and warm.index(max(warm)) == 1
assert max(cold) == F(149116725, 10655744)
stock = F(22, 10)
for bill, income in [(22, 30), (20, 30), (20, 30), (42, 60), (40, 60)]:
    assert stock >= F(bill, 10)
    stock += F(income-bill, 10)
assert stock < max(warm) < stock+2 < max(cold)
cap = stock+2-max(warm)
assert cap == F(79, 5)-max(cold)
print('Cold, prepared, maximum construction charge:', max(cold), max(warm), cap)
