from fractions import Fraction
from itertools import product

Q_MAX = 4


def energy(h, nbrs):
    return sum(x != h for x in nbrs)


def collide(h, r, q, nbrs, p):
    h2 = (h + r) % p
    q2 = q - (energy(h2, nbrs) - energy(h, nbrs))
    return (h2, (-r) % p, q2) if 0 <= q2 <= Q_MAX else (h, r, q)


def verify_nbrs(nbrs, p, w):
    qw = [w ** (Q_MAX - q) for q in range(Q_MAX + 1)]
    eh = [energy(h, nbrs) for h in range(p)]
    pi = [w ** (Q_MAX - e) for e in eh]
    trans = [[0] * p for _ in range(p)]
    states = accepted = 0
    for h in range(p):
        for r in range(p):
            for q in range(Q_MAX + 1):
                states += 1
                h2, r2, q2 = collide(h, r, q, nbrs, p)
                assert collide(h2, r2, q2, nbrs, p) == (h, r, q)
                assert eh[h2] + q2 == eh[h] + q
                if 0 <= q - (eh[(h + r) % p] - eh[h]) <= Q_MAX:
                    accepted += 1
                trans[h][h2] += qw[q]
    pairs = 0
    for h in range(p):
        for h2 in range(p):
            pairs += 1
            assert trans[h][h2] > 0
            assert pi[h] * trans[h][h2] == pi[h2] * trans[h2][h]
    return states, accepted, pairs, trans


def main():
    p9_nbrs = [(0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 1, 1), (0, 0, 1, 2), (0, 1, 2, 3), (2, 5, 5, 8)]
    cases = [(3, range(1, 5), None), (5, range(1, 5), None), (9, (4,), p9_nbrs)]
    tot_n = tot_s = tot_a = tot_p = 0
    for p, degrees, custom in cases:
        w = 64 * (p - 1) ** 3
        z_q = sum(w ** (Q_MAX - q) for q in range(Q_MAX + 1))
        for d in degrees:
            it = custom if custom is not None else product(range(p), repeat=d)
            n = s = a = pr = 0
            for nbrs in it:
                cs, ca, cp, _ = verify_nbrs(nbrs, p, w)
                n, s, a, pr = n + 1, s + cs, a + ca, pr + cp
            tot_n, tot_s, tot_a, tot_p = tot_n + n, tot_s + s, tot_a + a, tot_p + pr
            print(f"P={p} d={d}: nbrs={n} states={s} accepted={a} pairs={pr} OK")
        _, _, _, trans = verify_nbrs((0, 0, 0, 0), p, w)
        esc = Fraction(sum(trans[0][1:]), p * z_q)
        assert esc == Fraction(p - 1, p * z_q)
        print(f"P={p} cold star escape: {esc} (~{float(esc):.3e})")
    print(f"TOTAL: nbrs={tot_n} states={tot_s} accepted={tot_a} pairs={tot_p} ALL OK")


if __name__ == "__main__":
    main()
