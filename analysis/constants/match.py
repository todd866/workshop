#!/usr/bin/env python3
"""Do frequencies of relations of many prime modes line up with the dimensionless numbers of physics?
python3 match.py CODATA_ASCII [--backdrop K] [--top N]

A relation joins prime modes, each a few times at most; its frequency is log(a/b), a and b made of those primes. The form tried here is
the ratio of two such frequencies, log(a/b) / log(c/d): how many times one relation turns while the other turns once. For every
dimensionless constant in the CODATA table, and its reciprocal, each short relation c/d is tried as the unit, and the relation a/b
nearest to x * log(c/d) is found.

How lucky a match is: near the target the frequencies lie at some typical gap g. A miss of e then has the chance about 2e/g of
happening by luck, for one unit. Summed over all the units tried for that constant, this is the 'chance' column: the number of
matches this good to expect if nothing lines up. Only matches with chance well below 1 are leads, and a lead is something to look
at, not a result. With --backdrop K the same search is run on numbers moved off the primes by a fixed rule (K is the rule's seed),
to see how many leads that gives."""
import sys, math, bisect, argparse, itertools

ap = argparse.ArgumentParser(); ap.add_argument("codata"); ap.add_argument("--backdrop", type=int, default=-1); ap.add_argument("--top", type=int, default=40)
g = ap.parse_args()
PR = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
EXP = {2: 3, 3: 2, 5: 2}                      # 2, 3 and 5 may come up to 3, 2, 2 times; every other prime once
val = {p: float(p) for p in PR}
if g.backdrop >= 0: val = {p: p + ((i + g.backdrop + 1) * 0.6180339887498949) % 1 - 0.5 for i, p in enumerate(PR)}
L = {p: math.log(val[p]) for p in PR}

def rels(primes, maxmodes):
    rng = [range(-EXP.get(p, 1), EXP.get(p, 1) + 1) for p in primes]
    for z in itertools.product(*rng):
        m = sum(1 for e in z if e)
        if 0 < m <= maxmodes:
            f = sum(e * L[p] for e, p in zip(z, primes))
            if f > 0: yield f, z
num = sorted(rels(PR, 99))                    # every relation: the numerators
F = [f for f, _ in num]
den = list(rels(PR[:8], 3))                    # short relations, at most 3 modes from primes up to 19: the units
def show(z, primes=PR):
    a = "*".join(f"{p}^{e}" if e > 1 else str(p) for e, p in zip(z, primes) if e > 0) or "1"
    b = "*".join(f"{p}^{-e}" if e < -1 else str(p) for e, p in zip(z, primes) if e < 0) or "1"
    return f"{a}/{b}"

lines = open(g.codata, encoding="latin-1").read().split("\n"); start = [i for i, l in enumerate(lines) if l.startswith("-----")][0] + 1
consts = []
for l in lines[start:]:
    name, v, u, unit = l[:60].strip(), l[60:85].replace(" ", "").replace("...", ""), l[85:110].replace(" ", ""), l[110:].strip()
    if not l.strip() or unit or not v: continue
    x = float(v); dx = 0.0 if u.startswith("(exact)") else float(u)
    if x > 0: consts += [(name, x, dx), ("1 / " + name, 1 / x, dx / x / x)]
    elif x < 0: consts += [("minus " + name, -x, dx)]

out = []
for name, x, dx in consts:
    best = None; chance = 0.0
    for fd, zd in den:
        t = x * fd
        if t > F[-1] * 0.999: continue
        i = bisect.bisect_left(F, t)
        lo, hi = max(0, i - 6), min(len(F) - 1, i + 6)
        gap = (F[hi] - F[lo]) / max(1, hi - lo)
        for j in (i - 1, i):
            if 0 <= j < len(F):
                e = abs(F[j] / fd - x) / x; tol = max(e, dx / x)            # a miss inside the measured uncertainty counts as the uncertainty
                c = 2 * tol * x * fd / gap
                if best is None or c < best[0]: best = (c, e, F[j] / fd, num[j][1], zd)
        chance += 0
    # the chance of the best one, over every unit tried: each unit is one more try
    if best: out.append((best[0] * len(den), name, x, dx, best[1], best[2], show(best[3]), show(best[4], PR[:8]),
                         sum(1 for e in best[3] if e) + sum(1 for e in best[4] if e)))
out.sort()
print(f"{'backdrop %d' % g.backdrop if g.backdrop >= 0 else 'primes'}: {len(F)} relations, {len(den)} units, {len(consts)} numbers")
print("chance   modes  number                                         measured            relative miss  as log(a/b)/log(c/d)")
for c, name, x, dx, e, got, a, b, m in out[:g.top]:
    print(f"{c:8.3g}  {m:3d}  {name[:46]:46s} {x:<18.12g} {e:9.2g}  log({a}) / log({b})")
print("leads with chance below 0.05:", sum(1 for o in out if o[0] < 0.05), "  below 0.5:", sum(1 for o in out if o[0] < 0.5))
