"""Check continuous drift against exact finite patch transitions.
The band solver only proposes numbers. Integer inequalities certify both bounds.
"""
from fractions import Fraction as Q
from math import lcm

F, S = (Q(8, 9), Q(2, 5)), (Q(24, 25), Q(3, 2))
LOW, HIGH, MID = Q(42803, 1455643), Q(63779, 2128699), Q(5609447, 188952607)
D, J, R = Q(23, 450), Q(27, 50), Q(96, 247)


def claims(k):
    # For each unordered parent composition, singles 0/1 then pairs 00/01/11.
    rows = []
    for size in range(3):
        row = [Q(0)]*5
        for i, j in ((0, 0), (0, 1), (1, 0), (1, 1)):
            if i+j != size:
                continue
            orient = Q(1, 2) if i != j else Q(1)
            for bit, u in ((i, F[i]), (j, S[i])):
                row[bit] += orient*k*u
                for other, v in ((i, F[i]), (j, S[i])):
                    row[2+bit+other] += orient*(1-k)*u*v/(2*(F[i]+S[i]))
        rows.append(row)
    unit = lcm(*(a.denominator for row in rows for a in row))
    return [[int(a*unit) for a in row] for row in rows], unit


def states(n):
    return [(n-j-b, b, j) for j in range(n+1) for b in range(n-j+1)]


def transitions(row, source):
    offers = [sum(u*v for u, v in zip(source, col)) for col in zip(*row)]
    result = {}
    for old, count in enumerate(source):
        # Multiply all rates by twice the population size and the common unit.
        for new in range(3):
            if old == new:
                continue
            rate = 2*offers[2+new]
            if new == old+1:
                rate += (2-old)*offers[1]
            if new == old-1:
                rate += old*offers[0]
            if count*rate:
                target = list(source)
                target[old] -= 1
                target[new] += 1
                result[tuple(target)] = count*rate
    return result


def check_drift():
    cases = 0
    for k in (Q(0), LOW, MID, HIGH, Q(1, 2), Q(1)):
        row, unit = claims(k)
        for n in range(1, 15):
            for s in states(n):
                moves = transitions(row, s)
                p, m = Q(s[1]+2*s[2], 2*n), Q(s[1], 2*n)
                w = Q(208, 225)+D*p/2
                dp = (D*p*(1-p)-J*m)/2
                dm = (1-k)*(R-w)*m+k*(2*w*(p*(1-p)-m)+(1-2*p)*dp)
                norm = 4*n*n*unit
                assert sum((t[1]+2*t[2]-s[1]-2*s[2])*v for t, v in moves.items()) == dp*norm
                assert sum((t[1]-s[1])*v for t, v in moves.items()) == dm*norm
                cases += 1
    print("exact finite drifts", cases)


def audit_events():
    # Enumerate labelled slot replacements independently, including self-targets.
    cases = 0
    for k in (Q(0), Q(1, 50), MID, Q(1)):
        row, unit = claims(k)
        for n in range(1, 6):
            for s in states(n):
                layout = [(0, 0)]*s[0]+[(0, 1)]*s[1]+[(1, 1)]*s[2]
                direct = {}
                for pair in layout:
                    for i, j in (pair, pair[::-1]):
                        a, b = F[i], S[i]
                        mass = (a+b)/(2*n)
                        prob = (a*i+b*j)/(a+b)
                        labels = (1-prob, prob)
                        for target in layout:
                            def add(new, rate):
                                after = list(s)
                                after[sum(target)] -= 1
                                after[new] += 1
                                if tuple(after) != s and rate:
                                    u = tuple(after)
                                    direct[u] = direct.get(u, 0)+rate
                            for child, chance in enumerate(labels):
                                for retained in target:
                                    add(child+retained, mass*k*chance/2)
                                for sib, chance2 in enumerate(labels):
                                    add(child+sib, mass*(1-k)*chance*chance2/2)
                assert direct == {t: Q(v, 2*n*unit) for t, v in transitions(row, s).items()}
                cases += 1
    print("labelled replacement audits", cases)


def proposals(rows, n):
    # Solve for absorption chance and expected number of composition changes.
    length = len(rows)
    band = n+1
    matrix = []
    for i, row in enumerate(rows):
        total = sum(row.values())
        v = [0.0]*(2*band+3)
        v[band], v[-1] = 1., 1.
        for j, weight in row.items():
            if j == length:
                v[-2] += weight/total
            elif j >= 0:
                assert abs(j-i) <= band
                v[band+j-i] -= weight/total
        matrix.append(v)
    for i, v in enumerate(matrix):
        pivot = v[band]
        assert pivot > 0
        for j in range(i+1, min(length, i+band+1)):
            target = matrix[j]
            factor = target[band+i-j]/pivot
            if factor:
                for c in range(band+1, 2*band+1):
                    target[c+i-j] -= factor*v[c]
                target[-2] -= factor*v[-2]
                target[-1] -= factor*v[-1]
    out = []
    for col in (-2, -1):
        z = [0.0]*length
        for i in reversed(range(length)):
            v = matrix[i]
            rest = sum(v[band+j-i]*z[j] for j in range(i+1, min(length, i+band+1)))
            z[i] = (v[col]-rest)/v[band]
        out.append(z)
    return out


def certify(n, k):
    row, _ = claims(k)
    all_states = states(n)
    ids = {s: i-1 for i, s in enumerate(all_states)}
    rows = [{ids[t]: v for t, v in transitions(row, s).items()} for s in all_states[1:-1]]
    probability, lifetime = proposals(rows, n)
    unit = 10**16
    bounds = []
    for direction in (-1, 1):
        values = [round(unit*(p+direction*1e-11*t)) for p, t in zip(probability, lifetime)]
        values.extend([unit, 0])  # index len(rows) and index -1
        for i, moves in enumerate(rows):
            residual = sum(v*(values[i]-values[j]) for j, v in moves.items())
            assert direction*residual > 0, (n, k, direction, i, residual)
        bounds.append(values)
    for lo, hi in zip(*bounds):
        assert lo <= hi and hi-lo < unit//10000
    return [(Q(bounds[0][ids[s]], unit), Q(bounds[1][ids[s]], unit))
            for s in ((n-1, 1, 0), (n-1, 0, 1), (n-2, 2, 0))]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions required")
    audit_events()
    check_drift()
    for n in (2, 8, 16, 32, 64):
        for k in (Q(0), Q(1, 50), MID, Q(1)):
            bounds = certify(n, k)
            one, pair, split = bounds
            if not k:
                # Pure-patch chain is the biased gambler's ruin chain.
                rho = (F[0]+S[0])/(F[1]+S[1])
                exact = (1-rho)/(1-rho**n)
                assert pair[0] <= exact <= pair[1]
            if n == 64 and k == Q(1, 50):
                assert Q(20299, 10**6) < pair[0] <= pair[1] < Q(20300, 10**6)
                assert Q(10879, 10**6) < split[0] <= split[1] < Q(10880, 10**6)
                assert split[1] < Q(1, n) < pair[0]
                assert one[1] < Q(1, 2*n)
            if n == 64 and not k:
                assert Q(1, 2*n) < one[0]
            if n == 64 and k == 1:
                assert pair[1] < Q(1, 10**6)
            print(n, str(k), "one, paired, split",
                  *((int(l*10**7//1), int(-(-h*10**7//1))) for l, h in bounds),
                  "in units of 1e-7")
