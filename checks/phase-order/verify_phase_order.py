"""Exact checks and a seeded growth example for the shared count model."""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O so every assertion is checked.")

# Gate masks name the signs a link can retain on disagreement.
OFF, ZERO, ONE, FREE = range(4)


def stars(a, b, r, s, k):
    return tuple(k if i == r and j == s else FREE if i == r or j == s else 3-k
                 for i in range(a) for j in range(b))


def rectangles(a, b):
    return [(i*b+x, i*b+y, j*b+x, j*b+y)
            for i, j in combinations(range(a), 2) for x, y in combinations(range(b), 2)]


def can_jam(grid, squares):
    return any(grid[t] & grid[w] & k and grid[u] & grid[v] & (3-k)
               for t, u, v, w in squares for k in (ZERO, ONE))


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


def probe(a, b, gate, initial, latch):
    net = 0
    for flip, reset in product(range(2), repeat=2):
        diff = initial ^ flip
        moved = diff and gate != FREE and (latch ^ reset) != gate-1
        cells = len({(i % a, i % b) for i in range(6-diff)})
        net += 64*cells-338-8*moved
    return net


def admissions():
    for m, n, g, s, x in product(range(1, 5), range(1, 5), (ZERO, ONE, FREE), range(2), range(2)):
        v = probe(m, n, g, s, x)
        assert (v > 0) == (3 in (m, n) and (2 in (m, n) or 4 in (m, n)))
        if v > 0:
            assert v == 48+8*(g == FREE)
    eligible = 0
    for sizes in product(range(1, 5), repeat=6):
        count = sum(probe(x, y, FREE, 0, 0) > 0
                    for i, x in enumerate(sizes) for y in sizes[:i])
        assert count <= 9
        eligible += count == 9
    assert Q(eligible, 4**6) == Q(20, 512)


def packet(a, b, gates, bits, latches, branch):
    """Pay for all links at founding, only the applicant's links on growth."""
    total = 0
    for flip, reset in product(range(2), repeat=2):
        p = bits[:a]+tuple(x ^ flip for x in bits[a:])
        q = offsets(gates, a, b, p,
                    (v ^ reset for g, v in zip(gates, latches) if g == FREE))
        x = service(q, a, b, False)
        for t in range((a-1)*b if branch else 0, a*b):
            i, j = divmod(t, b)
            v = q[t]
            visits = (v == 0) + min(x[i]+(v == 1), x[a+j]+(v == -1))
            moved = v and gates[t] != FREE and (latches[t] ^ reset) != gates[t]-1
            total += 64*visits-338-8*moved
    return total


def all_layouts():
    # Independently build a concrete default for each unsafe layout.
    squares = rectangles(3, 3)
    winners = []
    unsafe = 0
    for grid in product((ZERO, ONE, FREE), repeat=9):
        risk = can_jam(grid, squares)
        if risk:
            unsafe += 1
            t, u, v, w, k = next((t, u, v, w, k)
                                  for t, u, v, w in squares for k in (ZERO, ONE)
                                  if grid[t] & grid[w] & k and grid[u] & grid[v] & (3-k))
            latches = [0]*9
            latches[t] = latches[w] = k-1
            latches[u] = latches[v] = 2-k
            assert packet(3, 3, grid, (0, 0, 0, 1, 1, 1), latches, False) < 0
        else:
            net = packet(3, 3, grid, (0, 1, 1, 0, 1, 0), (0,)*9, False)
            assert net == 432+8*grid.count(FREE) <= 464
            if net == 464:
                winners.append(grid)
    assert set(winners) == {stars(3, 3, i, j, k)
                            for i, j, k in product(range(3), range(3), (ZERO, ONE))}
    assert unsafe == 17701 and len(winners) == 18
    print('seed layouts', 3**9, 'forced defaults', unsafe, 'joint winners', len(winners))
    return winners


def bounds():
    seed = Q(20, 512)*Q(18, 3**9)
    assert seed == Q(5, 139968)
    # Repeated squaring over exact rational numbers would produce
    # millions of bits. These smaller inequalities are enough.
    assert (1-seed)**1024 < Q(965, 1000)
    assert Q(965, 1000)**512 < Q(1, 50000000)
    assert Q(63, 64) <= Q(255, 256)**4
    assert Q(255, 256)**1024 < Q(1, 50)
    assert Q(1, 50000000)+2**19*Q(1, 50)**24+3*Q(1, 50)**6*Q(50, 49) < Q(1, 10**7)


def random_bits(rng, n):
    return tuple(rng.getrandbits(1) for _ in range(n))


def found(rng, attempts, repeats):
    """Sample actual unclassified founders. Discard only on raw receipts."""
    best = 0
    selected = None
    for _ in range(attempts):
        sizes = [rng.randint(1, 4) for _ in range(6)]
        rows = [m for m in sizes if m == 3]
        cols = [m for m in sizes if m in (2, 4)]
        a, b = len(rows), len(cols)
        # The actual proposal has one random gate on each admitted pair.
        grid = tuple(rng.randint(1, 3) for _ in range(a*b))
        ceiling = 48*a*b+8*grid.count(FREE)
        if ceiling <= best:
            continue
        for _ in range(repeats):
            score = packet(a, b, grid, random_bits(rng, a+b), random_bits(rng, a*b), False)
            if score <= 0:
                break
            assert score == ceiling
        else:
            best = ceiling
            selected = grid, rows, cols
    print('founder score', best, 'proposals', attempts, 'packets per contender', repeats)
    return selected


def invitation(rng, grid, a, b, k, prior):
    net = {}
    for i in range(a):
        row = grid[i*b:i*b+b]
        for _ in range(k):
            # One donor display. Use independent latch and neighbour signs.
            start = rng.getrandbits(1)
            d = sum(g != FREE and start != rng.getrandbits(1) and g-1 != rng.getrandbits(1)
                    for g in row)
            income = packet(a+1, b, grid+row, random_bits(rng, a+1+b),
                            random_bits(rng, (a+1)*b), True)
            assert income < 0 or income == 48*b+8*row.count(FREE)
            net.setdefault(d, []).append((i, income))
    keys = sorted(net)
    # Compete all distinct actions on observed inputs. Either bit labelling
    # can implement the winner. Inherit responses on unpresented inputs.
    totals = {d: sum(v for _, v in net[d]) for d in keys}
    backed = {d: all(v > 0 for _, v in net[d]) for d in keys}
    candidates = [(sum(totals[d] for x, d in zip(actions, keys) if x), actions)
                  for actions in product(range(2), repeat=len(keys))
                  if all(not x or backed[d] for x, d in zip(actions, keys))]
    _, choice = max(candidates)
    rule = {**prior, **dict(zip(keys, choice))}
    parents = [i for d in keys if rule[d] for i, _ in net[d]]
    pooled = [d for d in keys if totals[d] > 0 and not rule[d]]
    if not parents:
        return None, rule, pooled
    return rng.choice(parents), rule, pooled


def growth(winners):
    rng = Random(314159)
    grid, rows, cols = found(rng, 200000, 512)
    assert grid in winners
    policy = {0: 1, 1: 1}
    for step in range(8):
        a, b = len(rows), len(cols)
        idx, policy, extra = invitation(rng, grid, a, b, 256, policy)
        print('size', a+b, 'donor', idx, 'permit', sorted(k for k in policy if policy[k]),
              'pooled extra', extra)
        assert idx is not None and 1 in extra
        grid += grid[idx*b:idx*b+b]
        rows.append(rows[idx])
        # Check the inherited structure after the decision, never to pick a winner.
        a += 1
        assert grid in {stars(a, b, i, j, k)
                        for i, j, k in product(range(a), range(b), (ZERO, ONE))}
        grid = tuple(grid[i*b+j] for j in range(b) for i in range(a))
        cols, rows = rows, cols
    assert len(rows) == len(cols) == 7
    print('final sides', len(rows), len(cols))


def word(m, z, lag):
    return tuple((z+max(0, i-lag)) % m == 0 for i in range(5))


def network(a, b, q):
    caps = [{} for _ in range(a+b)]
    for e, v in enumerate(q):
        i, j = divmod(e, b)
        caps[i][a+j] = v
        caps[a+j][i] = -v
    pairs = []
    for sites, pivot, w in ((range(1, a), a, a+1), (range(a+1, a+b), 0, 1)):
        for v in (-1, 0, 1):
            members = [i for i in sites if caps[i][pivot] == v]
            for i, j in zip(members[::2], members[1::2]):
                assert caps[i] == caps[j]
                pairs.append((i, j, w))
    assert 2*len(pairs)+8 >= a+b
    return caps, pairs


def listen(caps, pairs, sizes, zs, reverse, arbitrate=True):
    n = len(caps)
    x = [0]*n
    visits = [{j: int(q == 0) for j, q in row.items()} for row in caps]
    first = [[] for _ in pairs]
    order = tuple(reversed(range(n))) if reverse else tuple(range(n))
    for _ in range(5*n):
        ready = [x[i] < 5 and all(q+x[i] <= x[j] for j, q in row.items())
                 for i, row in enumerate(caps)]
        for u, (i, j, w) in enumerate(pairs):
            if x[i] == x[j]:
                assert ready[i] == ready[j]
                if ready[i]:
                    # Current position of the port, advanced only by
                    # actual settlements after its first. No round input.
                    position = (zs[u]+max(0, visits[i][w]-1)) % sizes[i]
                    if arbitrate:
                        ready[j if position == 0 else i] = False
            elif arbitrate:
                ready[i if x[i] > x[j] else j] = False
        v = next(i for i in order if ready[i])
        for u, (i, j, w) in enumerate(pairs):
            if v in (i, j) and len(first[u]) == x[v]:
                first[u].append(v == i)
        for j, q in caps[v].items():
            if q+x[v] < x[j]:
                visits[v][j] += 1
                visits[j][v] += 1
        x[v] += 1
    assert x == [5]*n
    assert all(visits[i][j] == 5+(q == 0) for i, row in enumerate(caps) for j, q in row.items())
    words = tuple(tuple(r) for r in first)
    if arbitrate:
        for z, (i, j, w), observed in zip(zs, pairs, words):
            labels = [t for t in range(sizes[i]) if word(sizes[i], t, caps[i][w] == -1) == observed]
            assert labels == [z]
    return words


def carrier_checks():
    # Independent finite-word fixtures. Recheck every bit by direct
    # simulation of the port with/without an initial skipped offer.
    controls = {(2, 0): ('10101', '01010'), (2, 1): ('11010', '00101'),
                (3, 0): ('10010', '00100', '01001'), (3, 1): ('11001', '00010', '00100'),
                (4, 0): ('10001', '00010', '00100', '01000'),
                (4, 1): ('11000', '00001', '00010', '00100')}
    for m, lag in product((2, 3, 4), (0, 1)):
        assert len({word(m, z, lag) for z in range(m)}) == m
        for z, fixture in enumerate(controls[m, lag]):
            assert tuple(c == '1' for c in fixture) == word(m, z, lag)
    # Exhaust every sign/latch input of a fixed six-site winner.
    trials = 0
    grid = stars(3, 3, 0, 0, ONE)
    sizes = (3, 3, 3, 2, 4, 2)
    for p in product(range(2), repeat=6):
        for sw in product(range(2), repeat=4):
            caps, pairs = network(3, 3, offsets(grid, 3, 3, p, sw))
            seen = set()
            for zs in product(*(range(sizes[i]) for i, _, _ in pairs)):
                words = listen(caps, pairs, sizes, zs, False)
                assert words == listen(caps, pairs, sizes, zs, True)
                assert words not in seen
                seen.add(words)
                trials += 1
    assert trials == 3808
    print('distinct assignment tests under both posting priorities', trials)
    a = b = 50
    rng = Random(209)
    sizes = (3,)*a + (2, 4)*(b//2)
    grid = stars(a, b, 0, 0, ONE)
    q = offsets(grid, a, b, random_bits(rng, a+b), random_bits(rng, grid.count(FREE)))
    caps, pairs = network(a, b, q)
    zs = [rng.randrange(sizes[i]) for i, _, _ in pairs]
    shifted = [(z+1) % sizes[i] for z, (i, _, _) in zip(zs, pairs)]
    t = listen(caps, pairs, sizes, zs, False)
    assert t == listen(caps, pairs, sizes, zs, True)
    other = listen(caps, pairs, sizes, shifted, False)
    assert all(x != y for x, y in zip(t, other))
    # Without the local rotor rule a fixed scheduler discards every phase.
    assert listen(caps, pairs, sizes, zs, False, False) == listen(caps, pairs, sizes, shifted, False, False)
    assert len(pairs) == 47
    print('100 sites, pairs', len(pairs), 'first changed word', t[0], other[0])


def fuel():
    for m, r in ((2, 3), (3, 2), (3, 4), (4, 3)):
        for visits in (5, 6):
            for offset in range(r):
                used = [{((z+t) % m, (offset+t) % r) for t in range(visits)}
                        for z in range(m)]
                addresses = list(product(range(m), range(r)))
                blind = max(Q(2*sum(cell not in s for s in used), m) for cell in addresses)
                assert blind == 2*(1-Q(visits//r, m))
                for lag in (0, 1):
                    decoded = {word(m, z, lag): z for z in range(m)}
                    full = 0
                    for z in range(m):
                        read = decoded[word(m, z, lag)]
                        pick = ((read+visits) % m, (offset+visits) % r)
                        # Mechanical control. Keep both rotors coupled for
                        # one more advance, without reading the word.
                        i, j = z, offset
                        for _ in range(visits):
                            i, j = (i+1) % m, (j+1) % r
                        assert pick == (i, j)
                        full += 2*(pick not in used[z])
                    assert Q(full, m) == 2*(visits < m*r)
            print('bank', m, r, visits, 'blind', blind, 'informed', Q(full, m))


if __name__ == '__main__':
    bounds()
    admissions()
    w = all_layouts()
    carrier_checks()
    fuel()
    growth(w)
