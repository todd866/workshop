"""Finite pair budgets. Run with Python 3.12, standard library."""
from math import cos, tau
from random import Random
from statistics import median, pstdev


def scores(group, B, L, omega):
    energy = [omega * 2**x[0] for x in group]
    s = [0.0]*len(group)
    for i, x in enumerate(group):
        for j in range(i):
            E = energy[i]+energy[j]
            g = .5 + (energy[i]*energy[j])**.5*cos(x[1]-group[j][1])/E
            p = (B//E)*max(0., g-L/E)
            s[i] += p/2
            s[j] += p/2
    return s


def run(seed, B=32, L=1, omega=1, shift=0, local=True, collective=True, migration=.1, jitter=.12):
    r = Random(seed)
    g, n = 32, 8
    pop = [[(r.uniform(-5, 5)+shift, r.random()*tau)
            for _ in range(n)] for _ in range(g)]
    records = []
    for t in range(301):
        rows = [scores(group, B, L, omega) for group in pop]
        weights = [sum(row) for row in rows]
        if t in (0, 100, 300):
            a = [x[0] for group in pop for x in group]
            records.append((median(a), pstdev(a), 2*sum(weights)/(g*n*(n-1))))
        if t == 300:
            break
        parents = r.choices(range(g), weights=weights if collective and sum(weights) else None, k=g)
        children = []
        for parent in parents:
            child = []
            for _ in range(n):
                j = r.randrange(g) if r.random() < migration else parent
                a, p = r.choices(pop[j], weights=rows[j] if local and sum(rows[j]) else None)[0]
                # Multiplicative action mutation and phase jitter. No clipping.
                child.append((a+r.uniform(-jitter,jitter), (p+tau/4+r.uniform(-.08,.08)) % tau))
            children.append(child)
        pop = children
    return records


def main():
    from fractions import Fraction as F
    for B in range(2, 101):
        ys = [n*(1-F(n,B)) for n in range(1,B)]
        assert [i+1 for i,v in enumerate(ys) if v == max(ys)] == sorted({B//2,(B+1)//2})
    assert scores([(0,0),(0,0)],32,1,1)==[4,4]
    assert scores([(0,0),(0,tau/2)],32,1,1)==[0,0]
    for name, opts in [('base',{}),('higher cost',dict(L=2)),('faster',dict(omega=4)),
                       ('larger budget',dict(B=64)),('low founders',dict(shift=-2)),
                       ('high founders',dict(shift=2)),('neutral',dict(local=False,collective=False)),
                       ('members',dict(collective=False)),('groups',dict(local=False))]:
        runs = [run(i, **opts) for i in range(8)]
        centers, spreads, yields = zip(*(r[-1] for r in runs))
        print(name, 'J median/min/max, log spread, yield',
              *(round(z,5) for z in (2**median(centers),2**min(centers),2**max(centers),
                                     median(spreads),median(yields))),flush=True)


if __name__ == '__main__':
    main()
