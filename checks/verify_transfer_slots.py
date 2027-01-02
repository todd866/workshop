"""Exact finite-slot sampling (without vs with replacement) at the neutral fee."""
from itertools import combinations
from math import comb
from verify_transfer_scarcity import prior, policies, vec

from verify_transfer_copies import (
    F, cost_factor, examples, levels, mix, regimes, score22,
)

SLOTS = 6
UNIT_COST = 5



def build_laws(without_replacement):
    laws = {}
    for n in range(SLOTS + 1):
        table = {}
        for x in levels:
            if without_replacement:
                row = {
                    k: F(comb(x, k) * comb(SLOTS - x, n - k), comb(SLOTS, n))
                    for k in range(n + 1)
                }
            else:
                row = {
                    k: F(comb(n, k) * (x ** k) * ((SLOTS - x) ** (n - k)), SLOTS ** n)
                    for k in range(n + 1)
                }
            assert sum(row.values(), F(0)) == 1
            table[x] = row
        laws[n] = table
    return laws


def attainable_counts(table, n):
    return tuple(k for k in range(n + 1) if any(table[x][k] > 0 for x in levels))


def best_for_n(M, h, table, n):
    counts = attainable_counts(table, n)
    best_gross = None
    best_triggers = []
    for r in range(len(counts) + 1):
        for trig in combinations(counts, r):
            u = {x: sum((table[x][k] for k in trig), F(0)) for x in levels}
            gross = score22(M, h, u) / cost_factor
            if best_gross is None or gross > best_gross:
                best_gross = gross
                best_triggers = [trig]
            elif gross == best_gross:
                best_triggers.append(trig)
    return counts, best_gross, best_gross - UNIT_COST * n, best_triggers



def prefix(n,k,x):
    # Probability of one specified ordered prefix, without replacement.
    return laws[n][x][k] / comb(n,k)


def trees(n,k,limit):
    mass = sum(prior[x]*prefix(n,k,x) for x in levels)
    yes = tuple(prefix(n,k,x) for x in levels)
    yield (F(0),)*5, F(0)
    yield yes, F(0)
    if n < limit:
        for u,c in trees(n+1,k,limit):
            for v,d in trees(n+1,k+1,limit):
                yield tuple(a+b for a,b in zip(u,v)), c+d+mass


def certify(n,k):
    # Lower bound on loss from perfect stock-two classification, including probes.
    if k >= 3 or n-k >= 4:
        return F(0)
    mass = sum(prior[x]*prefix(n,k,x) for x in levels)
    spend = UNIT_COST*mass + certify(n+1,k) + certify(n+1,k+1)
    assert spend < 119*prefix(n,k,2), (n,k,"share",float(spend))
    assert spend < 25*prefix(n,k,3), (n,k,"refuse",float(spend),float(25*prefix(n,k,3)))
    return spend


laws = build_laws(True)
repeat = build_laws(False)
assert laws[1] == repeat[1]
for idx, matrix in enumerate(examples):
    M = {xy: mix(w) for xy, w in matrix.items()}
    for label, h in regimes:
        for table in (laws, repeat):
            rows = [best_for_n(M, h, table[n], n) for n in range(7)]
            print(idx, label, table is laws, [round(float(t[2]), 3) for t in rows], rows[-1][3])
            nets = [r[2] for r in rows]
            if label == "redraw" or table is repeat:
                assert max(nets[1:]) < 0
            else:
                assert max(nets[1:4]) < 0 < nets[4] < nets[5] < nets[6]
        if label == "linked":
            vals = {s: score22(M,h,vec(s))/cost_factor for s in policies}
            assert all(M[x,x] > 0 for x in levels)
            for s in policies:
                assert vals[(2,)] - vals[s] >= 119*(2 not in s) + 25*(3 in s)
            for limit in (1,2,3):
                gain = max(score22(M,h,dict(zip(levels,u)))/cost_factor - UNIT_COST*c
                           for u,c in trees(0,0,limit))
                if limit < 3:
                    assert gain == 0
                else:
                    u = {x: prefix(3,0,x) for x in levels}
                    cost = UNIT_COST*sum(prior[x]*prefix(n,0,x)
                                         for x in levels for n in range(3))
                    assert gain == score22(M,h,u)/cost_factor - cost > 0
                print("depth",limit,float(gain))
            spend = certify(0,0)
            print("optimal probes",float(spend/UNIT_COST),"net",float(vals[(2,)]-spend))
