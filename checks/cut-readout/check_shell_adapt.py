"""Two-trait mutation and selection. Standard library only."""
from fractions import Fraction as Q
from math import comb, factorial, expm1, log1p, ceil


def entropy(k):
    # Minimum for k distinct 4-subsets: identify one vertex of disconnected
    # components to connect without changing H. Now k <= C(H+1,4).
    v = 4
    while comb(v, 4) < k:
        v += 1
    return v-1


def growth(k, price, g, w, cost=Q(1, 20)):
    f = max(Q(0), k*(k+1)-price*entropy(k))
    if not f:
        return Q(0)
    q = (1+g)**2
    repeat = w*max(Q(0), 1-q)/k
    clock = 1 + Q(k-1, k)*repeat/(1-repeat)
    # Off-diagonal probability for one accepted required mode, summing retries.
    off = 1/(max(Q(k), k-1+q)*(1-repeat))
    return f*factorial(k-1)*off**(k-1)/(clock+cost*g*g)


def model(k, price, steps, strict=False):
    states = [(g, w) for g in range(-steps, steps+1) for w in range(steps+1)]
    index = {s: i for i, s in enumerate(states)}
    rates = [growth(k, price, Q(g, steps), Q(w, steps)) for g, w in states]
    rows = []
    for i, (g, w) in enumerate(states):
        row = []
        for x in ((g+1,w), (g-1,w), (g,w+1), (g,w-1)):
            j = index.get(x, i)
            row.append(i if strict and rates[j] <= rates[i] else j)
        rows.append(row)
    return states, [float(v) for v in rates], rows


def run(steps, k=5, price=Q(10,3), strict=False, rounds=600):
    states, f, rows = model(k, price, steps, strict)
    start = states.index((0, 0))
    population = [float(i == start) for i in range(len(states))]
    survival = [1.0]*len(states)
    first = None
    for t in range(1, rounds+1):
        newborn = [0.0]*len(states)
        remain = [0.0]*len(states)
        for i, row in enumerate(rows):
            births = population[i]*f[i]
            newborn[i] += .99*births
            s = .99*survival[i]
            for j in row:
                newborn[j] += .0025*births
                s += .0025*survival[j]
            # Poisson intact daughters, mutation independent at each birth.
            remain[i] = -expm1(-f[i]*s)
        population, survival = newborn, remain
        if first is None and sum(population) > 1:
            first = t
    m = sum(population)
    shares = sum(x for x,(g,w) in zip(population,states) if g < 0 and w > 0)/m
    dominant = states[population.index(max(population))]
    print("mesh", steps, "strict", strict, "k", k, "price", price, "recovery", first,
          "share", shares, "mode", tuple(Q(i,steps) for i in dominant),
          "survival", survival[start], "founders for 50%", ceil(log1p(-.5)/log1p(-survival[start])))
    if strict:
        assert first is None and shares == 0
    else:
        assert first is not None and shares > .97


def grid():
    for price in (Q(2), Q(10,3), Q(4)):
        scores = {}
        for k in range(1,21):
            scores[k] = max((growth(k, price, Q(g,10), Q(w,10)), g, w)
                            for g in range(-10,11) for w in range(11))
        winner = max(scores, key=scores.get)
        print("grid", price, winner, scores[winner])
        if price == 2:
            assert winner == 4
        if price == Q(10,3):
            assert winner == 5
            assert all(v[0] <= Q(32,27) for k,v in scores.items() if k != 5)
    assert growth(5,Q(10,3),Q(0),Q(0)) == Q(16,25)
    assert growth(5,Q(10,3),Q(-1),Q(1)) == Q(5,4)


if __name__ == "__main__":
    grid()
    for s in (1, 2, 5, 10):
        run(s)
    run(10, strict=True)
    run(10, k=4, price=Q(2))
