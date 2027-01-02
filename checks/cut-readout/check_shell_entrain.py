"""Exact copying histories, entropy costs and floating-point waveform controls."""
from cmath import exp, pi
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial, prod


def word_prob(word, p, q, wait):
    mass = p[word[0]]
    for i, j in zip(word, word[1:]):
        mass *= p[j] * (q if i == j else 1)
        if wait:
            mass /= 1-(1-q)*p[i]
    return mass


def histories():
    count = 0
    for k in range(2, 7):
        for raw in product((1, 2), repeat=k):
            p = tuple(Q(i, sum(raw)) for i in raw)
            for q in (Q(1, 4), Q(1), Q(9, 4)):
                mass = sum(word_prob(w, p, q, True) for w in permutations(range(k)))
                norms = [1-(1-q)*x for x in p]
                assert mass == factorial(k-1)*sum(norms)*prod(p)/prod(norms)
                assert mass <= factorial(k-1)/(k-1+q)**(k-1)
                count += 1
    for q in (Q(1, 4), Q(1), Q(9, 4)):
        p = [Q(1, 5)]*5
        marginals = [Counter() for _ in p]
        for w in product(range(5), repeat=5):
            mass = word_prob(w, p, q, True)
            for s, i in enumerate(w):
                marginals[s][i] += mass
        assert all(list(m.values()) == p for m in marginals)
    assert sum(word_prob(w, p, Q(1, 4), False) for w in permutations(range(5))) == Q(24, 625)
    print(count, "power and response settings, all five-slot marginals and fixed attempts")


def waveform():
    # One common periodic signal. Project it onto a mode, drive the receiver
    # from zero for one update, then subtract or add its coherent response.
    N = 32
    cases = 0
    for k in range(2, 10):
        modes = [[exp(2j*pi*j*t/N) for t in range(N)] for j in range(1, k+1)]
        for phase in (0, 0.31, 1.77):
            z = [(j+1)*exp(1j*phase*(j+1)) for j in range(k)]
            signal = [sum(a*u[t] for a, u in zip(z, modes)) for t in range(N)]
            for i, u in enumerate(modes):
                coeff = sum(s*v.conjugate() for s, v in zip(signal, u))/N
                for sign in (-1, 1):
                    out = [s+sign*coeff*v/2 for s, v in zip(signal, u)]
                    for j, basis in enumerate(modes):
                        val = sum(s*v.conjugate() for s, v in zip(out, basis))/N
                        expected = (1+sign/2)**2 if i == j else 1
                        assert abs(abs(val/z[j])**2-expected) < 1e-11
                    cases += 1
    print(cases, "complex waveform controls")


def teams():
    edges = list(combinations(range(6), 2))
    shells = [sum(1 << edges.index(e) for e in combinations(t, 2))
              for t in combinations(range(6), 4)]
    readings = [sum(1 << j for j, (a, b) in enumerate(edges)
                    if (z >> a ^ z >> b) & 1) for z in range(64)]
    rows = Counter()
    for mask in range(1, 1 << len(shells)):
        used = 0
        for i, edges_of_shell in enumerate(shells):
            if mask >> i & 1:
                used |= edges_of_shell
        possible = Counter(r & used for r in readings)
        h = len(possible).bit_length()-1
        assert set(possible.values()) == {64 >> h}
        rows[mask.bit_count(), h] += 1
    assert sum(rows.values()) == 32767 and rows[5, 4] == 6
    for q, w in [(Q(1), 0), (Q(1, 4), 0), (Q(1, 4), Q(1, 20)), (Q(9, 4), 0)]:
        rates = {(k, h): max(0, k*(k+1)-Q(10, 3)*h)*factorial(k-1)
                 / (k-1+q)**(k-1) / (1+(k-1)*w) for k, h in rows}
        best = max(rates.values())
        wins = [s for s in rows if rates[s] == best]
        print(q, w, "five-shell rate", rates[5, 4], "max", best, "winners", wins)
        if q == Q(1, 4):
            assert wins == [(5, 4)] and best > 1
        else:
            assert best < 1


def bounded():
    # Unnormalised event tree. Empty slots are absorbing failures.
    for k in (4, 5):
        p = Q(1, k)
        for r in range(3):
            state = {(1 << j, j): p for j in range(k)}
            for _ in range(k-1):
                nxt = Counter()
                for (seen, i), mass in state.items():
                    for _ in range(r+1):
                        for j in range(k):
                            accepted = mass*p*(Q(1, 4) if i == j else 1)
                            nxt[seen | (1 << j), j] += accepted
                        mass *= p*Q(3, 4)
                state = nxt
            success = sum(m for (seen, _), m in state.items() if seen.bit_count() == k)
            for w in (Q(1, 50), Q(3, 100)):
                g = (k*(k+1)-Q(40, 3))*success/(1+(k-1)*w)
                print("bounded", k, r, w, g)
                if k == 5 and r == 1:
                    assert g == Q(279841, 270000 if w == Q(1, 50) else 280000)
                if k == 5 and r == 2 and w == Q(3, 100):
                    assert g == Q(6911834503, 6400000000)


if __name__ == "__main__":
    bounded()
    waveform()
    teams()
    histories()
