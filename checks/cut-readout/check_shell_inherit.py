"""Selection on heritable stride persistence. Standard library only."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import comb, factorial
from check_shell_stride import score, histogram
from check_shell_adapt import entropy


def counts(k):
    # State = visited mask, tip, last stride, equal adjacent strides.
    layer = {(1, 0, 0, 0): 1}
    for _ in range(k-1):
        new = defaultdict(int)
        for (mask, x, d, j), n in layer.items():
            for y in range(1, k):
                if mask & (1 << y):
                    continue
                e = (y-x) % k
                new[mask | (1 << y), y, e, j+(d == e)] += n
        layer = new
    h = Counter()
    for (_, _, _, j), n in layer.items():
        h[j] += n
    assert sum(h.values()) == factorial(k-1)
    return h


def coefficients(k, h):
    # Condition on exactly r forced reuses among k-2 decisions.
    for r in range(k-1):
        n = sum(v*comb(j, r) for j, v in h.items())
        yield F(n, comb(k-2, r)*(k-1)**(k-1-r))*(k*(k+1)-2*entropy(k))/(1+F(1,20)+F(1,k))


def rates(tables, cap, mesh, cost):
    result = {}
    for k in range(2, cap+1):
        bill = 1+F(1,20)+F(1,k)
        for i in range(mesh+1):
            p = F(i, mesh)
            result[k, i] = score(k, p, tables[k])*bill/(bill+cost*p*(k-2))
    return result


def certificate(tables, cap, winner):
    f = rates(tables, cap, 10, 0)
    best = f.pop((winner, 10))
    assert min(f[winner, i] for i in range(10))*10000 >= best
    assert max(f.values())*4 <= 3*best
    print("certified", cap, winner, best, max(f.values())/best)
    for k in range(3, cap+1):
        a = list(coefficients(k, tables[k]))
        assert max(a) == a[-1]
        if k != winner:
            assert max(a)*4 <= 3*best
        for i in range(11):
            p = F(i, 10)
            assert score(k, p, tables[k]) == sum(
                x*comb(k-2, r)*p**r*(1-p)**(k-2-r) for r, x in enumerate(a))


def compete(tables, cap, mesh=10, cost=0, mutation=F(1,100), rounds=610):
    # One unit per size at zero persistence. Integer common denominators
    # cancel on normalization. Use exact counts, including rare lineages.
    from math import lcm
    f = rates(tables, cap, mesh, cost)
    den = lcm(*(x.denominator for x in f.values()))
    weights = {s: int(x*den) for s, x in f.items()}
    u, v = mutation.numerator, mutation.denominator
    mass = {s: int(s[1] == 0) for s in f}
    history = []
    for t in range(1, rounds+1):
        new = dict.fromkeys(f, 0)
        for (k, i), x in mass.items():
            b = x*weights[k, i]
            new[k, i] += (v-2*u)*b
            new[k, min(mesh, i+1)] += u*b
            new[k, max(0, i-1)] += u*b
        mass = new
        sizes = Counter()
        for (k, i), x in mass.items():
            sizes[k] += x
        win = max(sizes, key=sizes.get)
        if not history or history[-1][1] != win:
            history.append((t, win))
    total = sum(mass.values())
    print(cap, mesh, cost, mutation, history, "winner", win,
          "share", sizes[win]/total, "p=1 within winner", mass[win, mesh]/sizes[win])
    if rounds == 610 and mesh == 10 and cost == 0 and mutation == F(1,100):
        assert 100*mass[{10: 9, 12: 11}[cap], 10] > 95*total
    return win


def main():
    tables = {k: counts(k) for k in range(2, 13)}
    for k in range(2, 11):
        assert tables[k] == histogram(k)
    for cap, winner in [(10, 9), (12, 11)]:
        certificate(tables, cap, winner)
        assert compete(tables, cap) == winner
        assert compete(tables, cap, mutation=F(0), rounds=60) == 4
        for cost in [F(1,10), 1, 4, 10]:
            compete(tables, cap, cost=cost, rounds=150)
        for mesh in [5, 20]:
            compete(tables, cap, mesh=mesh, rounds=150)


if __name__ == "__main__":
    main()
