"""Exact coordinate bounds for six editable bits under persistent mutation."""
from verify_echo_threeway import menu, price, Q
from pathlib import Path
import re

p = [7,4,4,1]
L,H = [list(menu(p,m)) for m in ([6,4,1,0],[7,3,0,1])]
S = 10**8
bits = (1,2,4,8,16,32)


def bounds(n):
    roots = {53} if n==3 else {9,10}
    def fitness(i,wide):
        table = H if wide or i>=32 else L
        return n*(16*2**44+table[i%32])-16*price*(i>=32)
    P = fitness(min(roots),False)
    cap = P+16*900000000
    upper = [max(fitness(i,0),fitness(i,1)) for i in range(64)]
    assert all(cap>=fitness(i,b)>cap//2 for i in range(64) for b in (0,1))
    assert all(fitness(i,b)==P for i in roots for b in (0,1))
    assert fitness(21,1)>fitness(21,0)>0
    v = [S*int(i in roots) for i in range(64)]
    v[21] = [0,6,10,45][n]*S//100
    pad = 16*[0,30,45,60][n]*10**6
    # Integer iteration proposes the table. Only the inequalities below
    # certify the result. No convergence of this search is required.
    for _ in range(80):
        for i in range(64):
            if i in roots or i==21:
                continue
            den = 599994*(P-upper[i])-600000*pad
            assert den>0
            v[i] = (cap*sum(v[i^k] for k in bits)+den-1)//den
    B = sum(v[32:])
    for i in range(64):
        if i in roots:
            continue
        F = upper[i] if i!=21 else (fitness(i,0)*v[i]+fitness(i,1)*B)/Q(v[i]+B)
        assert v[i]>0
        assert 10**6*(599994*v[i]*F+cap*sum(v[i^k] for k in bits)) <= 999999*599994*v[i]*P
    others = sum(v[i] for i in range(64) if i not in roots)
    if n==3:
        assert Q(S,S+others)>Q(63,100)
    else:
        assert Q(B,S+B)<Q(8 if n==1 else 18,100)
    return v


if __name__=="__main__":
    path = Path(__file__).resolve().parents[1]/"lean/mathlib/Unification/Signalling/EchoEntry.lean"
    tables = re.findall(r"^def box[123] : List Nat := \[(.*)\]$",path.read_text(),re.M)
    assert len(tables)==3
    for n in range(1,4):
        v = bounds(n)
        assert list(map(int,tables[n-1].split(",")))==v
        print(n,"payer cap" if n<3 else "target floor",
              float(Q(sum(v[32:]),S+sum(v[32:])) if n<3 else Q(S,sum(v))))
    assert 2**150 > S*(1200000**6)
    assert all(L[i]<L[0] for i in bits[:5]) and H[0]==L[0]
