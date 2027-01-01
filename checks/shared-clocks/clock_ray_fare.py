"""RayFare. Exact drift and finite absorption bounds using the RayNest solver."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import lcm
from clock_ray_nest import proposals, states, transitions

C, U, G = Q(19, 20), Q(43, 36), Q(27, 100)
CUT = C/U


def trait(y):
    if y > 1:
        x, d = y, Q(1)
    else:
        x, d = 2*y/(1+y*y), 2*y*y/(1+y*y)
    fast = Q(8, 9)-Q(7, 18)*d-x/10
    slow = Q(24, 25)+Q(27, 50)*d
    return fast, slow


def rates(y, s, r):
    # 0 is the challenger, 1 the paired clock builder. Use role outputs directly.
    data = (trait(y), trait(Q(1)))
    solos = (s, Q(0))
    rows = []
    for size in range(3):
        row = [Q(0)]*5
        for i, j in product((0, 1), repeat=2):
            if i+j != size:
                continue
            orient = Q(1, 2) if i != j else Q(1)
            for bit, u in ((i, data[i][0]), (j, data[i][1])):
                row[bit] += orient*r*u*solos[bit]
                row[2+2*bit] += orient*u*(1-solos[bit])/2
        rows.append(row)
    unit = lcm(*(a.denominator for row in rows for a in row))
    return [[int(a*unit) for a in row] for row in rows], unit


def audit():
    checked = 0
    for y, s, r in product([Q(j, 8) for j in range(17)],
                           [Q(j, 4) for j in range(5)], [Q(3, 4), CUT, Q(4, 5), Q(1)]):
        row, unit = rates(y, s, r)
        f, slow = trait(y)
        w, g = (f+slow)/2, (trait(Q(1))[1]-slow)/2
        assert 0 < w <= C and w+g <= U
        for n in (2, 5, 11):
            for state in states(n):
                moves = transitions(row, state)
                p, m = Q(state[1]+2*state[2], 2*n), Q(state[1], 2*n)
                a, b = C*p-g*m, w*(1-p)+g*m
                solo = r*s*b
                total = a+solo+(1-s)*b
                dp, dm = a-total*p, solo*p-(total+solo)*m
                norm = 4*n*n*unit
                assert sum((t[1]+2*t[2]-state[1]-2*state[2])*v
                           for t, v in moves.items()) == dp*norm
                assert sum((t[1]-state[1])*v for t, v in moves.items()) == dm*norm
                if r <= CUT and 0 < p < 1 and (w < C or s > 0):
                    assert C*dp-g*dm > 0
                if y == 0 and s == 1 and r == Q(3, 4) and state == (n-1, 1, 0):
                    assert dp < 0 < C*dp-g*dm
                checked += 1
    print("exact finite drift checks", checked)


def mixed_audit():
    # Enumerate unordered habitats directly, averaging only over the two roles.
    policies = [(Q(1), Q(0)), (Q(0), Q(1)), (Q(0), Q(0)),
                (Q(2, 3), Q(1, 2)), (Q(1), Q(1)), (Q(3, 2), Q(1, 4))]
    labels = list(range(len(policies)))
    pairs = list(combinations_with_replacement(labels, 2))
    w = [sum(trait(y))/2 for y, _ in policies]
    g = [(Q(3, 2)-trait(y)[1])/2 for y, _ in policies]

    def activity(i, j):
        return (C if i == j == 0 else
                (C-g[i+j])/2 if not i or not j else Q(0))

    events = []
    for i, j in pairs:
        rows = []
        # F sets the torque for both sites. S receives power under F's setting.
        for f, slow in [(i, j), (j, i)]:
            for who, power in [(f, trait(policies[f][0])[0]),
                               (slow, trait(policies[f][0])[1])]:
                rows.append((who, power/2))
        events.append(rows)
    count = 0
    for r in [Q(3, 4), CUT, Q(1)]:
        # Direct change in total activity for each source and target pair.
        change = {}
        for src, rows in enumerate(events):
            for target, (i, j) in enumerate(pairs):
                old = activity(i, j)
                step = Q(0)
                for who, power in rows:
                    s = policies[who][1]
                    step += power*(1-s)/2*(activity(who, who)-old)
                    step += power*r*s*((activity(who, i)+activity(who, j))/2-old)
                change[src, target] = step
        for ids in combinations_with_replacement(range(len(pairs)), 3):
            freq, outputs = [Q(0)]*len(labels), [Q(0)]*len(labels)
            for src in ids:
                for i in pairs[src]:
                    freq[i] += Q(1, 6)
                for i, power in events[src]:
                    outputs[i] += power/6
            p, a = freq[0], outputs[0]
            h = C*p-a
            assert a == sum(activity(*pairs[src]) for src in ids)/3
            predicted = Q(0)
            for i in labels[1:]:
                b, s = outputs[i], policies[i][1]
                predicted += a*(C-w[i])*freq[i]+(1-r)*s*a*b-r*s*b*(p*g[i]-h)
            actual = sum(change[src, tar] for src in ids for tar in ids)/9
            assert predicted == actual, (ids, [pairs[i] for i in ids], r, predicted, actual, freq, outputs, h)
            if r <= CUT and 0 < p < 1:
                assert actual > 0
            count += 1
    print("exact six-policy habitat checks", count)


def certify(n, y, s, r):
    row, _ = rates(y, s, r)
    all_states = states(n)
    ids = {state: i-1 for i, state in enumerate(all_states)}
    rows = [{ids[t]: v for t, v in transitions(row, state).items()}
            for state in all_states[1:-1]]
    probability, lifetime = proposals(rows, n)
    unit = 10**16
    bounds = []
    for direction in (-1, 1):
        values = [round(unit*(p+direction*1e-11*t)) for p, t in zip(probability, lifetime)]
        values.extend([unit, 0])
        for i, moves in enumerate(rows):
            residual = sum(v*(values[i]-values[j]) for j, v in moves.items())
            assert direction*residual > 0, (n, y, s, r, direction, i, residual)
        bounds.append(values)
    for lo, hi in zip(*bounds):
        assert lo <= hi and hi-lo < unit//100000
    for i in (ids[(n-1, 1, 0)], ids[(n-1, 0, 1)], ids[(0, 1, n-1)]):
        assert bounds[0][i] < bounds[1][i]
    def interval(state):
        i = ids[state]
        return Q(bounds[0][i], unit), Q(bounds[1][i], unit)
    reverse = interval((0, 1, n-1))
    return interval((n-1, 1, 0)), interval((n-1, 0, 1)), (1-reverse[1], 1-reverse[0])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions required")
    audit()
    mixed_audit()
    for n in (8, 32, 64):
        for y, s, r in [(Q(0), Q(1), x) for x in (Q(3, 4), CUT, Q(4, 5), Q(1))] + [
                (Q(0), Q(0), Q(3, 4)), (Q(1), Q(1), Q(3, 4))]:
            bounds = certify(n, y, s, r)
            if n == 64 and s == 1 and y == 0:
                lo, hi = bounds[0]
                if r == Q(3, 4):
                    assert Q(850141, 10**7) <= lo < hi <= Q(850142, 10**7)
                    assert bounds[2][1] < Q(26, 10**7)
                if r == 1:
                    assert hi < Q(1, 10**7)
                    assert bounds[2][0] > Q(1973610, 10**7)
            print(n, "trait", y, s, "ratio", r, "one, pair, reverse in units of 1e-7",
                  *((int(l*10**7//1), int(-(-h*10**7//1))) for l, h in bounds))
