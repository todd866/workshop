"""Exact finite contest. No numerical tolerances or search cutoff."""
from fractions import Fraction as F
from itertools import product


def contest(B, T, tau, L):
    B, T, tau, L = map(F, (B, T, tau, L))
    # Every member gets the same allowance. Every n >= B/L has zero credit.
    rows, actions = {}, {}
    for n in range(1, int(B/L)+1):
        row = []
        for speed, use in product((1, F(5,4), 2), (1, F(3,4))):
            rate = speed*n/T
            energy = use*B/n
            assert n <= rate*T and energy*n <= B
            useful = 1/(1+(rate*tau)**2)
            row.append(n*max(F(0), useful-L/energy))
        assert max(row) == row[0]
        rows[n] = row
        actions[n] = B*T/(2*n*n)
    total = sum(map(sum, rows.values()))
    assert total > 0
    draws = {n: (sum(r)/total, tuple(v/sum(r) if sum(r) else F(1,len(r)) for v in r))
             for n, r in rows.items()}
    member = max(rows, key=lambda n: rows[n][0])
    group = max(rows, key=lambda n: sum(rows[n]))
    return draws, member, group, actions[member]


if __name__ == "__main__":
    ref = contest(125,10,1,6)
    assert ref[1] == 5 and ref[3] == 25
    for N in (F(1,17), F(2,3), F(7), F(10**6)):
        assert contest(125/N,10*N,N,6/N) == ref
        faster = contest(125,10/N,1/N,6)
        assert faster[:3] == ref[:3] and faster[3] == ref[3]/N
    for args in ((125,10,1,6), (125,10,2,6), (125,10,0,6), (250,20,1,6),
                 (250,10,1,6), (125,10,1,12)):
        print(args, "best member n, best group n, best member action", contest(*args)[1:])
