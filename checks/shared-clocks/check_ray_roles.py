"""Bayes risks by interval integration and a finite local search, all exact."""
from fractions import Fraction as F
from itertools import product
from math import lcm


def risks(a, b):
    # Integer centres, noise half-width 7*k, a^2+b^2=169*k^2.
    k = lcm(a.denominator, b.denominator)
    aa, bb = int(k*a), int(k*b)
    assert aa*aa+bb*bb == 169*k*k
    cuts = sorted({aa*u+bb*v+7*k*w for u,v,w in product((-1,1), repeat=3)})
    loss = [0,0]
    for left, right in zip(cuts, cuts[1:]):
        for i in (0,1):
            tally = {}
            for x,y,z,u,v in product((-1,1), repeat=5):
                if abs(left+right-2*z*(aa*x+bb*y)) > 14*k:
                    continue
                s = (x,y)[i]
                key = (s*u,s*v)
                tally.setdefault(key,[0,0])[int(s>0)] += 3**((z,u,v).count(1))
            loss[i] += (right-left)*sum(map(min,tally.values()))
    return tuple(F(n,256*14*k) for n in loss)


def check():
    rows = []
    for i in range(416):
        t = F(i,1000)
        a,b = 13*(1-t*t)/(1+t*t),26*t/(1+t*t)
        if a < b:
            break
        strong,weak = (14*(F(1,4)-e)*F(32,3) for e in risks(a,b))
        assert strong == 14-max(0,7-a+b)
        assert weak == strong-2*max(0,7-b)
        rows.append((strong,weak))
    assert rows[200] == (14,10)
    assert rows[201][1] > rows[200][1]
    assert sum(rows[201]) < sum(rows[200])
    for m in range(25):
        r = F(m,48)
        scores = [((1-r)*w+r*s,(1-r)*s+r*w) for s,w in rows]
        assert any(min(pair)>F(35,3) for pair in scores) == (m>20)
        if m >= 14:
            for j in range(len(rows)-1):
                worse,better = (j,j+1) if j<200 else (j+1,j)
                assert all(x<y for x,y in zip(scores[worse],scores[better]))
    print(len(rows), "integrated mixers,", len(rows)*25, "sharing cases passed")


if __name__ == "__main__":
    check()
