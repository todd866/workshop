"""Exact cross-checks for KIT_MESH.md. Run with python3 kit_mesh.py."""
from fractions import Fraction as Q
from itertools import combinations, product

from kit_invasion import stroke

# Tiles are masks of the signs that a gate may retain on disagreement.
OFF, ZERO, ONE, FREE = range(4)


def rotors():
    """Try every common tape, both possible signs, all pairs of offsets."""
    trials = 0
    for a, b in product(range(1, 5), repeat=2):
        good = 3 in (a, b) and (2 in (a, b) or 4 in (a, b))
        best = {5: 0, 6: 0}
        for tape in product(range(2), repeat=5):
            totals = {(k, p): 0 for k in best for p in (0, 1)}
            for u, v in product(range(a), range(b)):
                revisits = 0
                for p in (0, 1):
                    x, y = u, v
                    cells = {(x, y)}
                    for i, c in enumerate(tape, 1):
                        signal = p ^ (i % 2)
                        x = stroke(x, signal, c, 0, a)
                        y = stroke(y, signal, c, 0, b)
                        cells.add((x, y))
                        if i >= 4:
                            totals[i+1, p] += len(cells)
                    revisits += len(cells) < 6
                    trials += 1
                assert revisits >= 1
            for (k, p), visits in totals.items():
                best[k] = max(best[k], Q(visits, a*b))
                if good:
                    predicts = all(c == (p ^ (i % 2)) for i, c in enumerate(tape, 1))
                    if k == 6:
                        assert (visits == 6*a*b) == predicts
        if good:
            assert best[5]+best[6] == 11
        else:
            assert best[5]+best[6] <= Q(41, 4)
    print('paired rotor trajectories', trials)


def stars(a, b, r, s, k):
    return tuple(k if i == r and j == s else FREE if i == r or j == s else 3-k
                 for i in range(a) for j in range(b))


def rectangles(a, b):
    return [(i*b+x, i*b+y, j*b+x, j*b+y)
            for i, j in combinations(range(a), 2) for x, y in combinations(range(b), 2)]


def classify(grid, squares):
    risky = set()
    could_be_universal = True
    for indices in squares:
        a, b, c, d = (grid[i] for i in indices)
        if not (a and b and c and d):
            continue
        if not (a == b == c == d != FREE):
            could_be_universal = False
        if ((a & d & ZERO) and (b & c & ONE)) or ((a & d & ONE) and (b & c & ZERO)):
            risky.update(indices)
    holes, free = grid.count(OFF), grid.count(FREE)
    safe = free - sum(grid[i] == FREE for i in risky)
    return holes, free, safe, len(risky), could_be_universal


def exhaust(a, b):
    squares = rectangles(a, b)
    best = 12*a*b + 2*(a+b-2)
    local = (FREE,)*b + (ZERO,)*((a-1)*b)
    escape = a*b+1
    winners = set()
    universal = set()
    for grid in product(range(4), repeat=a*b):
        holes, free, safe, risk, possible = classify(grid, squares)
        assert safe <= (a+b+holes if holes else a+b-2)
        ceiling = 12*(a*b-holes)+2*free-5*risk
        assert ceiling <= best
        if ceiling == best:
            winners.add(grid)
        if not holes and ceiling > 12*a*b + 2*b:
            escape = min(escape, sum(x != y for x, y in zip(grid, local)))
        if possible:
            assert free <= 3*holes
            assert ceiling <= 12*a*b
            if ceiling == 12*a*b:
                universal.add(grid)
    assert universal == {(ZERO,)*(a*b), (ONE,)*(a*b)}
    if min(a, b) >= 3:
        assert winners == {stars(a, b, i, j, k)
                           for i, j, k in product(range(a), range(b), (ZERO, ONE))}
        assert escape == 3
        print('fewest gate edits escaping one free row', escape)
    print('shape', (a, b), 'layouts', 4**(a*b), 'ceiling attained', len(winners))
    return winners


def offsets(grid, a, b, phase, switches):
    """Use one independent switch per free link even if not exercised."""
    draw = iter(switches)
    out = []
    for t, gate in enumerate(grid):
        i, j = divmod(t, b)
        keep = next(draw) if gate == FREE else gate-1
        assert gate != OFF
        out.append((phase[a+j]-phase[i]) * (1-2*keep))
    return tuple(out)


def coherent(q, a, b, skip=None):
    # Integrate from a reference row and column after optionally dropping one site.
    rows = [i for i in range(a) if i != skip]
    cols = [j for j in range(b) if a+j != skip]
    r, s = rows[0], cols[0]
    return all(q[i*b+j] == q[i*b+s] + q[r*b+j] - q[r*b+s] for i in rows for j in cols)


def service(q, a, b, reverse):
    """Run individual posts. Do not use a cycle test or a height to choose them."""
    incident = [[] for _ in range(a+b)]
    for t, v in enumerate(q):
        i, j = divmod(t, b)
        incident[i].append((a+j, v))
        incident[a+j].append((i, -v))
    x = [0]*(a+b)
    order = range(a+b-1, -1, -1) if reverse else range(a+b)
    while True:
        for i in order:
            if x[i] < 5 and all(v+x[i] <= x[j] for j, v in incident[i]):
                x[i] += 1
                break
        else:
            return tuple(x)


def chances(a, b):
    def block(k):
        return Q(3, 4)**k + Q(1, 4)**k
    x, y = block(a-1), block(b-1)
    return x*y/2, (1-x)*(1-y)


def feed(a, b, layouts):
    trials = 0
    for grid in layouts:
        total = count = gross = two_out = 0
        for p in product(range(2), repeat=a+b):
            for switches in product(range(2), repeat=grid.count(FREE)):
                q = offsets(grid, a, b, p, switches)
                for reverse in (False, True):
                    assert service(q, a, b, reverse) == (5,)*(a+b)
                count += coherent(q, a, b)
                two_out += not any(coherent(q, a, b, i) for i in range(a+b))
                total += 1
                gross += 2*(5*a*b+q.count(0))
        assert (Q(count, total), Q(two_out, total)) == chances(a, b)
        assert gross == 11*a*b*total
        trials += total
    print('shape', (a, b), 'queue starts', trials, 'all vs exactly N-2', chances(a, b))


def recruits():
    tests = 0
    for b in range(3, 8):
        # New owner only collects the last row. Test both incumbent polarities.
        squares = [sq for sq in rectangles(4, b) if sq[-1] >= 3*b]
        for k in (ZERO, ONE):
            incumbent = stars(3, b, 0, 1, k)
            expected = stars(4, b, 0, 1, k)[3*b:]
            for row in product(range(4), repeat=b):
                grid = incumbent + row
                exposed = set()
                for i, j, x, y in squares:
                    for u, v in ((ZERO, ONE), (ONE, ZERO)):
                        if grid[i] & grid[y] & u and grid[j] & grid[x] & v:
                            exposed.update((x, y))
                upper = 12*(b-row.count(OFF))+2*row.count(FREE)-5*len(exposed)
                assert upper <= 12*b+2
                assert (upper == 12*b+2) == (row == expected)
                tests += 1
    print('self-interested entrant rows', tests)


def controls():
    # Four edges with alternating pending offers jam, while orienting
    # every disagreement to the row side serves everything but can curl.
    assert service((1, -1, -1, 1), 2, 2, False) == (0,)*4
    assert service((1, 0, 0, 1), 2, 2, True) == (5,)*4
    assert not coherent((1, 0, 0, 1), 2, 2)
    for n in range(6, 101):
        cap = n*n//4
        best = 12*cap+2*(n-2)
        for a in range(n+1):
            for b in range(n+1-a):
                upper = 14*a*b if min(a, b) < 2 else 12*a*b+2*(a+b-2)
                assert upper <= best
                assert (upper == best) == (a+b == n and abs(a-b) <= 1)
    for m, n, r, s in product(range(1, 12), repeat=4):
        old = 12*(m*n+r*s)+2*(m+n+r+s)
        new = 12*(m+r)*(n+s)+2*(m+n+r+s-2)
        assert new-old > 2*min(m*n, r*s)
    whole, core_only = chances(50, 50)
    print('N=100 global probability %.10g, exactly 98 %.10g, premium %.8f%%' %
          (whole, core_only, 100*Q(2*98, 12*2500+2*98)))


if __name__ == '__main__':
    rotors()
    controls()
    recruits()
    exhaust(2, 2)
    feed(3, 3, exhaust(3, 3))
    for a, b in ((3, 4), (4, 4), (3, 5)):
        feed(a, b, [stars(a, b, 0, 0, ONE)])
