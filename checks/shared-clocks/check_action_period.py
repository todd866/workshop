"""Exact checks on an externally replenished, phase-timed receiver."""
from fractions import Fraction as Q


def run(E, w, L, m=10):
    B, T = m*E, m/w
    scores = []
    for n in range(1, int(B/L)+2):  # all larger scores vanish
        energy, rate = B/n, n/T
        gain = 1/(1+(rate/w)**2)
        action = energy/(2*rate)
        score = n*max(Q(0), gain-L/energy)
        assert action == Q(m*m, 2*n*n)*E/w
        assert score == n*max(Q(0), 1/(1+Q(n,m)**2)-Q(n,m)*L/E)
        if score > 0:
            assert action > L/w
        scores.append((score,n,action))
    return max(scores) if max(scores)[0] else None


if __name__ == "__main__":
    cases = 0
    for p in range(1, 6):
        for k in range(1, 65):
            I = Q(1,2**k)
            E, w = I**p, p*I**(p-1)
            L = Q(12,25)*E
            best = run(E,w,L)
            assert best == (Q(14,5), 5, 2*I/p)
            assert run(E/7,w/7,L/7) == best
            cases += 1
    print(cases, "power-law cases with shrinking selected action")
    assert run(Q(1,16),Q(1),Q(1)) is None
    for k in range(65):
        w = Q(2**k)
        assert run(Q(25),w,Q(12)) == (Q(14,5),5,50/w)
    print("fixed fee, same winning count, action ratio", 2**64)
