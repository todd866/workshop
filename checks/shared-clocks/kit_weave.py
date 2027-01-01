"""Exact checks for KIT_WEAVE. Python 3.10+, standard library only."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product, permutations


def tickets(x, i):
    return 2 << sum(y > x[i] for y in x)


def move(x, i, step):
    return tuple(v+step*(j == i) for j, v in enumerate(x))


def moves(x, cap=False):
    for i in range(len(x)):
        for dx, w in ((1, tickets(x, i)), (-1, 1)):
            y = move(x, i, dx)
            if not cap or max(y)-min(y) <= 1:
                yield y, dx, w


def row_check():
    checks = 0
    for n in range(1, 6):
        for x in product(range(-2, 3), repeat=n):
            row = list(moves(x))
            z = sum(w for _, _, w in row)
            # n times the centered sum of squares.
            def spread(y):
                return n*sum(t*t for t in y)-sum(y)**2
            inc = sum(w*(spread(y)-spread(x)) for y, _, w in row)
            dist = sum(abs(i-j) for i in x for j in x)
            assert inc <= (n-1)*z - 2*dist
            if n in (2, 3):
                for i, j in permutations(range(n), 2):
                    if x[i] <= x[j]:
                        continue
                    a, b = tickets(x, i)+1, tickets(x, j)+1
                    assert (a, b, z) in {(3, 5, 8), (3, 5, 13), (3, 9, 15),
                                          (3, 9, 17), (3, 5, 17), (5, 9, 17)}
                    power = F(4, 3)**(x[i]-x[j])
                    v = power+1/power
                    drift = ((F(a, 3)-F(b, 4))*power+(F(b, 3)-F(a, 4))/power)/z
                    assert drift+v/100000 <= -v/80+F(1, 8)
            if n == 2:
                gap = lambda u: max(u)-min(u)
                assert sum(w*(4*d+gap(y)-gap(x)) for y, d, w in row) == 14
            if n == 3:
                f = lambda u: 9*sum(u)+6*max(u)-4*min(u)
                g = lambda u: 17*f(u)-2*(len(set(u)) == 1)
                assert sum(w*(f(y)-f(x)) for y, _, w in row) == 77-2*(len(set(x)) == 1)
                assert sum(w*(g(y)-g(x)) for y, _, w in row) >= 1293
                if max(x)-min(x) <= 1:
                    h = lambda u: (0, 100, 32)[sum(t > min(u) for t in u)]
                    assert sum(w*(335*d+h(y)-h(x)-189)
                               for y, d, w in moves(x, True)) == 0
            checks += 1
    print(checks, "labelled height rows")


def coupling_check():
    contacts = batches = 0
    for n in range(1, 5):
        for x in product(range(-2, 1), repeat=n):
            # Coupled states obey y >= x after shifting the smaller one.
            for diff in product(range(3), repeat=n):
                y = tuple(u+v for u, v in zip(x, diff))+(0,)
                for i in range(n):
                    for k in range(2**(n+1)):
                        assert x[i]+(k < tickets(x, i)) <= y[i]+(k < tickets(y, i))
                        contacts += 1
            if max(x) != 0:
                continue
            for order in permutations(range(n)):
                y = (0,)*n+(1,)
                old = x
                for i in order:
                    old = move(old, i, int(2 < tickets(old, i)))
                    y = move(y, i, int(2 < tickets(y, i)))
                assert min(y[i]-old[i] for i in range(n)) >= 1
                batches += 1
    print(contacts, "ticket inequalities and", batches, "strict gain batches")


def normal(y):
    v = min(y)
    return tuple(t-v for t in sorted(y))


@lru_cache(None)
def kernel(x, cap):
    data = {}
    for y, d, w in moves(x, cap):
        edge = normal(y), d
        data[edge] = data.get(edge, 0)+w
    return sum(data.values()), [(y, d, w) for (y, d), w in data.items()]


def enclose(n, cap, budgets):
    # All masses are lower bounds on probabilities times unit. Rounding
    # and states beyond the cutoff are charged worst-case rewards ±1.
    unit = 10**24
    dist = {(0,)*n: unit}
    gain = error = 0
    out = {}
    for t in range(1, n*max(budgets)+1):
        new = {}
        for x, mass in dist.items():
            z, edges = kernel(x, cap)
            for y, direction, w in edges:
                weight = mass*w//z
                if weight and y[-1] <= 48:
                    new[y] = new.get(y, 0)+weight
                    gain += direction*weight
        dist = new
        error += unit-sum(new.values())
        if t % n == 0 and t//n in budgets:
            out[t//n] = F(gain-error, t*unit), F(gain+error, t*unit)
    return out


def contest():
    budgets = range(1, 1001)
    last = None
    switches = []
    margin = F(1)
    pair, trio, hard = (enclose(n, cap, budgets) for n, cap in
                        ((2, False), (3, False), (3, True)))
    c = F(3, 28)
    print("m  pair  flexible  strict  group_gain  strict_gain  max_width")
    for m in budgets:
        p, t, h = pair[m], trio[m], hard[m]
        gain = lambda x: (3*x[0]-2*p[1]-F(1, 3)-4*c,
                          3*x[1]-2*p[0]-F(1, 3)-4*c)
        g, rigid = gain(t), gain(h)
        width = max(b-a for a, b in (p, t, h, g, rigid))
        assert width < F(1, 10**6)
        intervals = (g, rigid, (t[0]-h[1], t[1]-h[0]))
        assert all(a*b > 0 for a, b in intervals)
        margin = min(margin, *(abs(x) for ab in intervals for x in ab))
        signs = "".join("+" if a > 0 else "-" for a, _ in intervals)
        if signs != last:
            switches.append((m, signs))
            last = signs
        if m in (1, 2, 5, 10, 20, 50, 100, 200, 500, 1000) or m == switches[-1][0]:
            print(m, *[f"{float((a+b)/2):.8f}" for a, b in (p, t, h, g, rigid)],
                  f"{float(width):.3g}")
        if m == 1000:
            assert g[0] > 0 > rigid[1]
            assert t[1]-p[0]-c < 0 < t[0]-p[1]-c+F(1, 120)
            assert t[0]-2*c-F(1, 3)-F(2, 120) > 0
    assert switches == [(1, "---"), (3, "-+-"), (16, "++-"), (20, "+++"), (47, "+-+")]
    assert margin > F(24, 10**6)
    print("switches (flex gain, strict gain, flex minus strict)", switches)
    print("minimum certified distance to zero", float(margin))
    # Perturbed finite-budget intervals, valid at all m >= 1000.
    p0, p1 = F(7, 15)-F(1, 1500), F(7, 15)+F(1, 50000)
    t0, t1 = F(1293, 2279)-F(1, 800), F(77, 135)+F(1, 50000)
    for p, t in product((p0, p1), (t0, t1)):
        a, b = t-p-c, t-F(1, 3)-2*c
        assert a < 0 < a+F(1, 120) and b > F(1, 60)
        assert 2*a+b > 0 and a+F(9, 10)*(b-a)/3 > 0
        assert 3*(F(189, 335)+F(1, 50000))-2*p-F(1, 3)-4*c < 0
        assert t-F(1, 4) < F(1, 3) < p-F(1, 8)


if __name__ == "__main__":
    row_check()
    coupling_check()
    contest()
