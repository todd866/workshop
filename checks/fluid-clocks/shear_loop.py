"""Reproduce the finite ShearLoop controls. Python 3.11+, standard library."""
from fractions import Fraction as Q
from itertools import product, permutations, combinations
from collections import Counter
from math import gcd


def sign(word, mask):
    return 1 - 2 * ((word & mask).bit_count() % 2)


def hidden_triangle():
    # Three 2 by 2 banks. Enumerate the latent generator separately from the tilt.
    loops = [1 << (2*i+j) | 1 << (4+2*j+k) | 1 << (8+2*k+i)
             for i, j, k in product(range(2), repeat=3)]
    channels = [1 << i | 1 << (4+j) | 1 << (8+k)
                for i, j, k in product(range(4), repeat=3)]
    assert len(set(loops)) == 8 and len(set(channels)) == 64
    for num, den in [(0, 1), (1, 2), (1, 1)]:
        count = Counter()
        for mask in loops:
            i, j, k = [a for a in range(12) if mask >> a & 1]
            for word in range(4096):
                if word & mask:
                    continue
                for x, y, z, err in product(range(2), repeat=4):
                    entry = ((x ^ y) << i) | ((y ^ z) << j) | ((z ^ x ^ err) << k)
                    count[word | entry] += den + (-1)**err * num
        for w in range(4096):
            assert count[w] == 2*(8*den + num*sum(sign(w, mask) for mask in loops))
        for a, b in combinations(range(3), 2):
            pairs = Counter()
            for w, weight in count.items():
                pairs[(w >> (4*a) & 15, w >> (4*b) & 15)] += weight
            assert len(pairs) == 256 and set(pairs.values()) == {count.total() // 256}
        # Walsh transform of integer weights gives all sign-product expectations.
        f = [count[w] for w in range(4096)]
        for bit in range(12):
            for i in range(4096):
                j = i ^ (1 << bit)
                if i < j:
                    f[i], f[j] = f[i]+f[j], f[i]-f[j]
        for a in channels:
            assert Q(f[a], f[0]) == (Q(num, 8*den) if a in loops else 0)
            for b in channels:
                assert f[a ^ b] == f[0] * (a == b)
    print("4096 sign inputs, 3 biases, all pair laws and 64 x 64 second moments pass")


def residues(d, m, q):
    return [sum(a*b for a, b in zip(row, q)) % m**3
            for row in product(range(d), repeat=3)]


def contest():
    # At equally spaced slots: exact cross coefficients are residue matches.
    # Optimise real gain by completing the square, with gamma = rho = 1.
    m = 2
    opts = list(product(range(5), repeat=3))
    table = {q: residues(2, 2, q) for q in opts}
    hist = {q: Counter(row) for q, row in table.items()}
    winners = []
    for q, s in product(opts, repeat=2):
        diagonal = sum(a == b for a, b in zip(table[q], table[s]))
        power = sum(n * hist[s][a] for a, n in hist[q].items())
        score = Q(diagonal**2, power)
        assert score <= 8
        if score == 8:
            winners.append((q, s))
    assert len(winners) == 12 and all(q == s for q, s in winners)
    assert len([1 for q, s in winners if sum(q)+sum(s) == 14]) == 6
    for m in range(2, 9, 2):
        counts = Counter(residues(2*m, m, (1, m, m*m)))
        assert len(counts) == m**3 and set(counts.values()) == {8}
        assert Q(sum(counts.values())**2, sum(v*v for v in counts.values())) == m**3
    print("15625 independent bank pairs, 12 maxima, 6 slowest, oversized zero-cost ties pass")


def first_failure(m, q):
    # Row inner product vanishes iff at least one digit sum vanishes.
    for lag in range(1, m**3):
        if not any(lag*r % (m*m) == 0 and lag*r % (m**3) for r in q):
            return lag
    return m**3


def growth(m):
    # No prescribed ladder in the search, only integer rates and the shortest window.
    best = {}
    full = 0
    for q in product(range(m*m+1), repeat=3):
        last = first_failure(m, q)
        full += last == m**3
        cost = sum(q)
        for h in (1, 2, m+1, m*m+1, m**3):
            if h <= last:
                if h not in best or cost < best[h][0]:
                    best[h] = cost, set()
                if cost == best[h][0]:
                    best[h][1].add(q)
    assert full == 6*m*sum(gcd(i, m) == 1 for i in range(m))**2
    for h, (_, winners) in best.items():
        target = (m*m if h > 1 else 0, m if h > m else 0, 1 if h > m*m else 0)
        assert winners == set(permutations(target))
    L = Q(m**3-1, m)
    costs = [k*L + L**3/(3*k) for k in range(1, 2*m*m+1)]
    assert L**2 <= min(costs) <= costs[m*m-1] <= Q(4*m**4, 3)
    print(f"m={m}: {full} full tables, slowest {sorted(best[m**3][1])[0]}, "
          f"least damping {min(costs)}")


def insertions():
    # m=2. Allow independently chosen rate triples, equal weights,
    # first slot fixed at zero. Time grid twice as fine as the winning gaps.
    # At rank h the cross table G F* must be scalar I. The zero row fixes
    # that scalar, so the two banks must coincide in every accepted slot.
    opts = list(product(range(5), repeat=3))
    phases = {(q, t): tuple(r*t % 16 for r in q) for q in opts for t in range(17)}
    times = [0]
    tested = 0
    for h in range(2, 9):
        best, chosen = None, set()
        for t in sorted(set(range(17)) - set(times)):
            slots = times + [t]
            for q, s in product(opts, repeat=2):
                tested += 1
                if not all(phases[q, j] == phases[s, j] for j in slots):
                    continue
                if not all(any((a-b)*r % 16 == 8 for r in q)
                           for a, b in combinations(slots, 2)):
                    continue
                cost = max(slots), sum(q)+sum(s)
                if best is None or cost < best:
                    best, chosen = cost, set()
                if cost == best:
                    chosen.add((t, q, s))
        seq = (4, 2 if h > 2 else 0, 1 if h > 4 else 0)
        times.append(2*(h-1))
        assert chosen == {(times[-1], q, q) for q in permutations(seq)}
    print(f"{tested} insertion trials, shortest slots {times} in half-gap units")


if __name__ == "__main__":
    hidden_triangle()
    contest()
    insertions()
    for width in range(2, 7):
        growth(width)
