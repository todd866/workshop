"""Direct paths, independent pair encounters and a common-environment control."""
from fractions import Fraction as F
from itertools import product
from math import comb

T = range(3)
paths = list(product((0, 1), repeat=3))


def intake(i, j, flips, private=0):
    sign = [0]
    for a in flips:
        sign.append(sign[-1] ^ a)
    stock = [0, 0]
    for t in range(4):
        ok = [sign[t] == sign[k+1 if t > k else 0] for k in (i, j)]
        for r in (0, 1):
            stock[r] += int(ok[r]) * (private if private else 2-int(ok[1-r]))
    assert min(stock) >= 2
    return stock


def encounter(i, j, flips, private=0):
    stock = intake(i, j, flips, private)
    return tuple(next(t for t in T if k+t+1 >= 5) for k in stock)


def conditional(i, j, k):
    row = [F(0)]*3
    for path in paths:
        n = sum(path)
        if n <= k:
            weight = F(comb(3-n, k-n), comb(3, k)*2**(k+1))
            for t in encounter(i, j, path):
                row[t] += weight
    assert sum(row) == 1
    return row


def kernel(i, j, f, private=0):
    row = [F(0)]*3
    for path in paths:
        n = sum(path)
        for t in encounter(i, j, path, private):
            row[t] += f**n * (1-f)**(3-n) / 2
    assert sum(row) == 1 and min(row) >= f*f/2
    return row


def equilibrium(f, private=0):
    rows = {(i,j): list(map(float, kernel(i,j,f,private))) for i,j in product(T, repeat=2)}
    answers = []
    for initial in T:
        x = [float(i == initial) for i in T]
        for _ in range(80):
            x = [sum(x[i]*x[j]*rows[i,j][t] for i,j in rows) for t in T]
            # Re-normalise to suppress floating-point mass drift.
            x = [a/sum(x) for a in x]
        answers.append(x)
    assert max(max(col)-min(col) for col in zip(*answers)) < 1e-12
    return answers[0]


if __name__ == "__main__":
    for i,j,path in product(T,T,paths):
        assert encounter(i,j,path,2) == (0,0)
        assert encounter(i,j,path,1)[0] == encounter(i,i,path)[0]
        if i == j:
            assert len(set(encounter(i,j,path))) == 1
    for k in range(4):
        rows = [conditional(i,j,k) for i,j in product(T,repeat=2)]
        print(k, [min(col)*48 for col in zip(*rows)])
        assert sum(min(col) for col in zip(*rows)) >= F(33,48)
    for n in range(51):
        f = F(n,100)
        for i,j in product(T,repeat=2):
            row = kernel(i,j,f)
            cond = [conditional(i,j,k) for k in range(4)]
            for t in T:
                assert row[t] == sum(comb(3,k)*(2*f)**k*(1-2*f)**(3-k)*cond[k][t]
                                     for k in range(4))
    for m in (1,7,13,64):
        f = (1-F(9,10)**m)/2
        print(m, [round(x*100,4) for x in equilibrium(f)])
        if m == 7:
            print('partition', [round(x*100,4) for x in equilibrium(f,1)])
            r = kernel(0,0,f)
            for pairs in (1, 4, 8, 16, 32):
                all_three = 1-sum((1-a)**pairs for a in r)+sum(a**pairs for a in r)
                print(pairs, round(float(all_three)*100,5))
