"""Local waiting, shared receivers and single-entry mutation contests.

All transition probabilities are fractions. The finite-time calculation
rounds down componentwise and bounds the missing probability explicitly.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product


if not __debug__:
    raise RuntimeError("Enable assertions")


def bit(table, index):
    return (table >> (1-index)) & 1


def charge(table):
    return 2 * (table in (1, 2))


def order(a, b, x, y, coin):
    wa, wb = bit(a, x), bit(b, y)
    if wa and wb:
        return None
    return coin if wa == wb else wa


def fixtures():
    # Columns count stalls, A, B, A with x=0, B with y=0.
    reference = [
        (0,4,4,2,2), (0,6,2,3,2), (0,6,2,3,0), (0,8,0,4,0),
        (0,2,6,2,3), (2,3,3,3,3), (2,3,3,3,0), (4,4,0,4,0),
        (0,2,6,0,3), (2,3,3,0,3), (2,3,3,0,0), (4,4,0,0,0),
        (0,0,8,0,4), (4,0,4,0,4), (4,0,4,0,0), (8,0,0,0,0)]
    for a, b in product(range(4), repeat=2):
        tally = Counter()
        for x, y, coin in product(range(2), repeat=3):
            first = order(a, b, x, y, coin)
            tally[first] += 1
            tally[first, x if first == 0 else y] += 1
        actual = tuple(tally[i] for i in (None, 0, 1, (0, 0), (1, 0)))
        assert actual == reference[4*a+b], (a, b, actual)
    print("checked 16 first-arrival laws")


def draw(z, guess, visits, u=0):
    used = {((z+t) % 2, (u+t) % 3) for t in range(visits)}
    return 64 * (((guess+5) % 2, (u+5) % 3) not in used)


def bank_check():
    for z, guess, u, visits in product(range(2), range(2), range(3), (5, 6)):
        assert draw(z, guess, visits, u) == 64*(visits == 5 and z == guess)
        # Keeping the original joint rotor connected gives the same result
        # as a correct guess, even when its offset was never communicated.
        used = {((z+t) % 2, (u+t) % 3) for t in range(visits)}
        assert 64*(((z+visits) % 2, (u+visits) % 3) not in used) == draw(z, z, visits, u)


@lru_cache(None)
def accounts(tables, blind=False):
    a, b, c, d = tables
    gross = [0, 0]
    for x, y, coin, visits in product(range(2), range(2), range(2), (5, 6)):
        first = order(a, b, x, y, coin)
        if first is None:
            continue
        for i, (z, table) in enumerate(((x, c), (y, d))):
            # In the control, independently relabel each sender's phase
            # for the final lookup. Keep all stalls and order frequencies.
            gross[i] += (sum(draw(v, bit(table, first), visits) for v in range(2))//2
                         if blind else draw(z, bit(table, first), visits))
    assert all(x % 16 == 0 for x in gross)
    receipts = (0, 0, gross[0]//16, gross[1]//16)
    net = tuple(r-charge(t) for r, t in zip(receipts, tables))
    return (9+sum(net),) + tuple(9+n for n in net)


def reverse_inputs(t):
    return 2*bit(t, 1)+bit(t, 0)


def orbit(t):
    # Reverse the labels of either private bit, then optionally swap sites.
    a, b, c, d = t
    for i, j in product(range(2), repeat=2):
        p = reverse_inputs(a) if i else a
        q = reverse_inputs(b) if j else b
        r, s = c ^ (3*i), d ^ (3*j)
        yield p, q, r, s
        yield q, p, reverse_inputs(s), reverse_inputs(r)


codes = list(product(range(4), repeat=4))
rep = {t: min(orbit(t)) for t in codes}
classes = sorted(set(rep.values()))
idx = {t: i for i, t in enumerate(classes)}
start = idx[rep[0, 0, 0, 0]]
target = {idx[rep[t]] for t in codes if accounts(t)[0] == 45}


def optima():
    assert len(classes) == 36 and len(target) == 1
    for t in codes:
        w = accounts(t)[0]
        assert w == accounts(rep[t])[0]
        assert w <= 45 and accounts(t, True)[0] <= 41
        a, b, c, d = t
        matches = ((a in (1, 2) and b == 0 and c == a and d in (0, 3)) or
                   (b in (1, 2) and a == 0 and d == reverse_inputs(b) and c in (0, 3)))
        assert (w == 45) == matches
    print("codes", len(codes), "orbits", len(classes), "weights", sorted(
        Counter(accounts(t)[0] for t in codes).items()))


@lru_cache(None)
def fix(x, y, m):
    if x == y:
        return Q(1, m)
    return Q((y-x)*y**(m-1), y**m-x**m)


def mix(t, k, r, blind):
    acc = accounts(t, blind)
    return r.numerator*acc[0] + (r.denominator-r.numerator)*acc[k+1]


def row(t, m, r, blind):
    source = idx[rep[t]]
    p = Counter({source: Q(1)})
    for k, change in product(range(4), (1, 2)):
        other = t[:k]+(t[k]^change,)+t[k+1:]
        dest = idx[rep[other]]
        x, y = mix(t, k, r, blind), mix(other, k, r, blind)
        chance = fix(x, y, m)/8
        assert chance > 0 and chance/fix(y, x, m) == Q(y, x)**(m-1)/8
        p[dest] += chance
        p[source] -= chance
    assert min(p.values()) >= 0 and sum(p.values()) == 1
    return p


def kernel(m, r, blind):
    rows = [row(t, m, r, blind) for t in classes]
    for t in codes:
        assert row(t, m, r, blind) == rows[idx[rep[t]]]
    if r == 1:
        weights = Counter()
        for t in codes:
            weights[idx[rep[t]]] += accounts(t, blind)[0]**(m-1)
        for i, p in enumerate(rows):
            for j, v in p.items():
                assert weights[i]*v == weights[j]*rows[j][i]
        steady = Q(sum(weights[i] for i in target), sum(weights.values()))
        print("stationary", m, "shuffled" if blind else "ordinary", float(steady))
    return rows


def probability(m, r, steps, blind=False):
    # Entries A_ij are floors of D times transition probabilities.
    # Losing mass here and at each multiplication can only lower the
    # true component probabilities. Charge all lost mass to the upper end.
    D = 10**32
    transition = kernel(m, r, blind)
    matrix = [[(j, int(p*D)) for j, p in t.items()] for t in transition]
    v = [0]*len(classes)
    v[start] = D
    for _ in range(steps):
        raw = [0]*len(v)
        for a, entry in zip(v, matrix):
            for j, b in entry:
                raw[j] += a*b
        v = [x//D for x in raw]
    lo = sum(v[i] for i in target)
    hi = lo+D-sum(v)
    assert 0 <= lo <= hi <= D and hi-lo <= (len(classes)+9)*steps
    print("M", m, "group", r, "steps", steps, "shuffle", blind,
          "lower", lo, "upper", hi, "denominator", D)
    return Q(lo, D), Q(hi, D)


def independent(steps, m, r):
    # Independent full-state replay. No symmetry reduction or orbit keys.
    # Solve the birth/death recurrence by summing its geometric increments.
    # Propagate upper bounds backwards from the target using ceilings.
    D = 10**24
    @lru_cache(None)
    def transition(x, y):
        return Q(1, 8*sum(Q(x, y)**j for j in range(m)))

    rows = []
    v = []
    for i, t in enumerate(codes):
        assert i == sum(x*4**(3-j) for j, x in enumerate(t))
        v.append(D if accounts(t)[0] == 45 else 0)
        weights = {}
        for j in range(8):
            k = 3-j//2
            def purse(code):
                group, *local = accounts(code)
                return r*group + (1-r)*local[k]
            weights[i ^ (1 << j)] = transition(purse(t), purse(codes[i ^ (1 << j)]))
        weights[i] = 1-sum(weights.values())
        assert min(weights.values()) >= 0
        rows.append([(j, -(-D*p//1)) for j, p in weights.items()])
    for _ in range(steps):
        v = [(sum(v[j]*p for j, p in row)+D-1)//D for row in rows]
    # For entries <= 1 there is <= 9/D in coefficient rounding and
    # <= 1/D at each step. Clamp before a new step if this ever changes.
        assert max(v) <= D
    return Q(v[0]-10*steps, D), Q(v[0], D)


def checks():
    runs = {}
    def check(m, r, low, up, blind=False):
        lo, hi = probability(m, r, 4000, blind)
        assert Q(low) < lo <= hi < Q(up)
        runs[m, r, blind] = lo, hi

    check(16, Q(1), "0.34148", "0.34149")
    check(32, Q(1), "0.69625", "0.69626")
    check(64, Q(1), "0.91794", "0.91795")
    check(128, Q(1), "0.17507", "0.17508")
    check(64, Q(0), "0.00000008068", "0.00000008070")
    check(64, Q(1, 4), "0.01261", "0.01262")
    check(64, Q(1, 2), "0.60700", "0.60701")
    check(64, Q(3, 4), "0.87084", "0.87085")
    check(64, Q(1), "0.0009206", "0.0009207", True)
    for r in (Q(1), Q(1, 2), Q(0)):
        low, high = independent(4000, 64, r)
        lo, hi = runs[64, r, False]
        assert low <= lo <= hi <= high
        print("full-state reverse check", r, float(low), float(high))
    # Nothing informative can fix before the first substitution.
    assert all(accounts(tuple(change if i == j else 0 for i in range(4)))[0] == 39
               for j, change in product(range(4), (1, 2)))
    for m in (64, 128, 256):
        first = fix(41, 39, m)
        print("M", m, "mean proposals to first substitution", float(1/first),
              "union upper", float(min(1, 4000*first)))
    assert 4000*fix(41, 39, 256) < Q(1, 1000)


if __name__ == '__main__':
    fixtures()
    bank_check()
    optima()
    checks()
