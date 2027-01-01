"""RayBeat. Exact continuous exposure and integer energy search. Python 3.10+."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt


def level(n):
    # Zero acts as a stationary reference, with level above all tested speeds.
    return 100 if n == 0 else (n & -n).bit_length()-1


def eligible(v):
    a, b = (sorted(map(level, bank)) for bank in (v[:3], v[3:]))
    return len(set(a)) == len(set(b)) == 3 and not set(a[:2]) & set(b[:2])


def unique_minimum(v):
    # Enumerate the 15 nonconstant moments directly.
    pairs = [()] + list(combinations(v[:3], 2))
    other = [()] + list(combinations(v[3:], 2))
    for a, b in product(pairs, other):
        if a or b:
            levels = list(map(level, a+b))
            if levels.count(min(levels)) != 1:
                return False
    return True


def exposure(v, phase):
    # Exact sign integration between all half-turns, with no sampling grid.
    cuts = {Q(0), Q(1)}
    for w, p in zip(v, phase):
        if w:
            for h in range(int(2*p)+1, int(2*(w+p))+1):
                t = (Q(h, 2)-p)/w
                if 0 < t < 1:
                    cuts.add(t)
    cuts = sorted(cuts)
    hist = [Q(0)]*16
    for a, b in zip(cuts, cuts[1:]):
        t = (a+b)/2
        y = [int(2*(w*t+p)) % 2 for w, p in zip(v, phase)]
        label = sum((y[i] ^ y[i-i%3]) << j for j, i in enumerate((1, 2, 4, 5)))
        hist[label] += b-a
    assert sum(hist) == 1
    return hist


def energy_search(cap=485):
    # Sort within banks. A repeated speed within a bank already violates the
    # two-position necessary condition, including two stationary references.
    banks = [(sum(x*x for x in g), g) for g in combinations(range(isqrt(cap)+1), 3)
             if sum(x*x for x in g) <= cap]
    banks.sort()
    best = {}
    count = 0
    for ea, a in banks:
        for eb, b in banks:
            if ea+eb > cap:
                break
            if a > b:
                continue
            v = a+b
            count += 1
            if not eligible(v):
                continue
            assert unique_minimum(v)
            for key in ("free", "moving" if min(v) else "fixed",
                        "distinct" if min(v) and len(set(v)) == 6 else "other"):
                best[key] = min(best.get(key, (cap+1, ())), (ea+eb, v))
    print(count, "integer bank pairs within cost cap")
    for k, target in [("free", 85), ("moving", 357), ("distinct", 485)]:
        print(k, best[k])
        assert best[k][0] == target


def main():
    energy_search()
    n = 0
    for v in [(1, 2, 4, 4, 8, 16), (1, 2, 4, 12, 8, 16), (1, 2, 0, 4, 8, 0),
              (3, 10, 12, 20, 24, 48)]:
        assert eligible(v) and unique_minimum(v)
        for offset in range(32):
            p = [Q((offset*(2*i+1)+i*i) % 37, 37) for i in range(6)]
            assert exposure(v, p) == [Q(1, 16)]*16
            n += 1
    print(n, "exact continuous timing checks")
    # Equal low levels in two otherwise suitable banks break the four-way test.
    v = (1, 2, 4, 1, 2, 4)
    assert not eligible(v)
    assert exposure(v, [Q(0)]*6)[0] == Q(1, 4)
    assert exposure(v, [Q(0)]*5+[Q(1, 2)])[0] == 0
    # One full continuous turn at identical speed with independent uniform starts.
    # The probability of keeping agreement in a bank given earlier agreement
    # is (1-u)^3+u^3. Integrate its square over uniform disagreement u.
    coeff = (1, -3, 3)
    moment2 = sum(Q(a*b, i+j+1) for i, a in enumerate(coeff)
                  for j, b in enumerate(coeff))/16
    assert moment2 == Q(3, 160) and 2*Q(1, 16)-moment2 == Q(17, 160)
    # All sign changes in this example land on a sixteenth of a turn.
    from collections import Counter
    for shift, target in [(1, Q(1, 8)), (3, Q(0))]:
        phase = [Q(0)]*3+[Q(1, 4), Q(shift, 4), Q(1, 4)]
        assert exposure(v, phase)[0] == target
        rows = [tuple(int(2*(w*Q(2*k+1, 32)+p)) % 2
                      for w, p in zip(v, phase)) for k in range(16)]
        for i, j in combinations(range(6), 2):
            assert Counter((row[i], row[j]) for row in rows) == {
                pair: 4 for pair in product((0, 1), repeat=2)}
        assert all((a ^ c ^ d ^ e) == (shift == 3) for a, b, c, d, e, f in rows)
    print("Both phase choices pass all 15 pair checks, access 1/8 versus 0")
    # Discrete two-phase ensemble only, unlike the continuous calculation above.
    observed = [exposure((1,)*6, [Q(e, 2) for e in phase])[0]
                for phase in product((0, 1), repeat=6)]
    assert sum(observed)/64 == Q(1, 16)
    assert sum(1-(1-d)**2 for d in observed)/64 == Q(1, 16)
    assert 1-(1-Q(1, 16))**2 == Q(31, 256)


if __name__ == "__main__":
    main()
