"""Exact transfer calculation with fresh uniform draws on every reset."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations
from math import factorial, gcd
from check_shell_adapt import entropy, growth


def histogram(k):
    # Count permutations of phases independently of Lean's stride tree.
    out = Counter()
    for seq in permutations(range(1, k)):
        d = [(y-x) % k for x, y in zip((0,)+seq, seq)]
        out[sum(x == y for x, y in zip(d, d[1:]))] += 1
    assert sum(out.values()) == factorial(k-1)
    assert out[k-2] == sum(gcd(i, k) == 1 for i in range(1, k))
    return out


def score(k, p, h, price=2):
    m = k-1
    prob = sum(c*(1+(m-1)*p)**j*(1-p)**(m-1-j)
               for j, c in h.items()) / m**m
    gross = max(0, k*(k+1)-price*entropy(k))
    return gross*prob/(1+F(1,20)+F(1,k))


def main():
    tables = {k: histogram(k) for k in range(2, 11)}
    assert tables[4] == {0: 4, 2: 2}
    assert tables[5] == {0: 8, 1: 12, 3: 4}
    for k, h in tables.items():
        assert score(k, F(0), h) == growth(k, F(2), F(-1), F(1))
    # Fixed stride. Count orbits by direct walking, without a primality test.
    fixed = {}
    for k in range(2, 41):
        good = sum(len({(i*d) % k for i in range(k)}) == k for d in range(1, k))
        fixed[k] = F(good, k-1)*max(0, k*(k+1)-2*entropy(k))/(1+F(1,20)+F(1,k))
        if k in tables:
            assert fixed[k] == score(k, F(1), tables[k])
    for cap in (8, 9, 10, 11, 12, 20, 40):
        win = max(range(2, cap+1), key=fixed.get)
        print("locked, cap", cap, "winner", win, fixed[win])
    last = None
    changes = []
    for i in range(1001):
        p = F(i, 1000)
        rates = {k: score(k, p, h) for k, h in tables.items()}
        assert rates[5]-rates[4] == (-313+1287*p+661*p**2+7293*p**3)/780
        win = tuple(k for k in rates if rates[k] == max(rates.values()))
        if win != last or i == 1000:
            print(p, win, float(max(rates.values())))
        if win != last:
            changes.append((i, win))
        last = win
    assert changes == [(0, (4,)), (188, (5,)), (656, (7,)), (862, (9,))]
    # Equal starting shares, proportional replacement at each generation.
    for p in (F(0), F(1, 2), F(3, 4), F(1)):
        mass = {k: score(k, p, h)**50 for k, h in tables.items()}
        k = max(mass, key=mass.get)
        print("p", p, "leader after 50", k, "share", float(mass[k]/sum(mass.values())))


if __name__ == "__main__":
    main()
