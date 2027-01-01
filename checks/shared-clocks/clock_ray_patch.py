"""Exact three-site settlement and selection checks. Run with Python 3.10+."""
from collections import defaultdict
from fractions import Fraction as F
from math import comb

import clock_ray_race as race


def exp_box(t):
    low, high = race.exp_bounds(F(t, 8000))
    return low**8, high**8


def check_box(rows, box):
    assert len(rows) == len(box)
    for (lo, hi), (left, right) in zip(rows, box):
        assert exp_box(right)[1] < lo <= hi < exp_box(left)[0]


s = race.source
check_box(s.births(F(16, 100), 1, (s.I, s.I), False), [(406, 407), (1102, 1103)])
for price in (235, 240, 245):
    check_box(s.births(F(price, 1000), F(1, 2), s.H, True),
              [(504, 526), (1130, 1211), (3167, 5380)])
check_box(s.births(F(16, 100), F(1, 2), s.H, True),
          [(365, 367), (688, 691), (1167, 1172), (2121, 2135)])
print("Slow-time enclosures and payment counts passed")


def routes(order, h, i):
    # 0 = vacant, 1 = H, 2 = I. Two distinct founders even in pure patches.
    # A, B have identical responses in each pure patch.
    out = defaultdict(F)
    sites = frozenset(range(3))

    def visit(k, owners, paid, weight):
        if not weight:
            return
        free = {j for j in sites if not owners[j]}
        if k == len(order) or not free:
            out[owners.count(1), owners.count(2)] += weight
            return
        who = order[k]
        choices = sites - paid.get(who, frozenset())
        assert choices and free <= choices
        v = h if who in "HA" else i
        for probe in choices:
            if probe in free:
                options = [(probe, F(1))]
            else:
                options = [(probe, 1-v)] + [(j, v/len(free)) for j in free]
            for dest, prob in options:
                new = list(owners)
                if dest in free:
                    new[dest] = 1 if who in "HA" else 2
                used = paid.get(who, frozenset()) | {dest}
                visit(k+1, new, {**paid, who: used}, weight*prob/len(choices))

    visit(0, [0]*3, {}, F(1))
    assert sum(out.values()) == 1
    return out


def y(h, i):
    return (2+h)*(1-i)/6


def vacancy(v):
    return (1-v)**2*(4+v)/12


# Degree at most one in a fresh response probability per attempt.
# On the mixed tree use a tensor grid for the two rates.
for j in range(4):
    for k in range(3):
        h, i = F(j, 3), F(k, 2)
        law = routes("IHIHH", h, i)
        assert law[2, 1] == y(h, i) and law[1, 2] == 1-y(h, i)
for n in (4, 6):
    for j in range(n+1):
        v = F(j, n)
        law = routes("AB"*(n//2), v, v)
        assert sum(p for counts, p in law.items() if sum(counts) == 2) == (
            vacancy(v) if n == 4 else 0)
        assert all(sum(counts) in (2, 3) for counts in law)
control = routes("HIHIH", F(0), F(0))
assert sum(a*p for (a, _), p in control.items()) == 2
assert all(a+b == 3 for a, b in control)
print("Mixed, pure and equal-price routing controls passed")


def mass(n, p):
    a, d = p.numerator, p.denominator
    w = [comb(n, j)*a**j*(d-a)**(n-j) for j in range(n+1)]
    assert sum(w) == d**n
    return w, d**n


def finite(b, v):
    # a=c=2b. Y mixed double wins, Z pure I vacancies.
    wy, dy = mass(b, y(v, v))
    wz, dz = mass(2*b, vacancy(v))
    tail = [0]*(len(wz)+1)
    for k in reversed(range(len(wz))):
        tail[k] = tail[k+1]+wz[k]
    reversal = loss = tie = 0
    for j, p in enumerate(wy):
        t = b-2*j
        if t > 0:
            reversal += p*tail[t+1]
            loss += p*(dz-tail[t])
        if t >= 0:
            tie += p*wz[t]
    return tuple(F(n, dy*dz) for n in (reversal, loss, tie))


for v in (F(0), F(1, 4), F(1, 2), F(1)):
    share = (7+y(v, v))/(15-2*vacancy(v))
    assert 2*y(v, v)+2*vacancy(v)-1 == (v**3-9*v+2)/6
    print("response", v, "H share of mean counts", share)
    for b in (3, 300):
        rev, loss, tie = finite(b, v)
        print("b", b, "joint reversal, overall H loss, tie", *map(float, (rev, loss, tie)))
        assert 0 <= rev+loss+tie <= 1
        if b == 300 and v == 0:
            assert F(99999983, 10**8) < rev < F(99999984, 10**8)
        if b == 300 and v == F(1, 2):
            assert loss > 1-F(2, 10**12)
        if b == 3 and v == 0:
            assert F(318, 1000) < rev < F(319, 1000)
        if v == 1:
            assert loss == 1 and rev == tie == 0
