#!/usr/bin/env python3
"""Do forms built from relations of prime modes land on the fundamental numbers of physics more often than luck?
python3 cross.py CODATA [--backdrops 500] [--jobs 16] [--out OUT]

Six numbers, with their CODATA 2022 uncertainties: 1/alpha, m_p/m_e, m_mu/m_e, m_tau/m_e, m_n/m_p, the weak mixing angle (each, or its
reciprocal). Forms, each from a result in the Lean files, none with a fitted real number:
  rational   a/b                                     a, b made of primes up to 37
  ratio      log(a/b) / log(c/d)                     how often one relation turns while another turns once; c/d joins at most 3 modes
  cancel     (2^n - 1) log(a/b) / log(c/d)           the 2^n - 1 of the cancellation of detunings, n = 1..20
  transfer   1 / (1 + (log(a/b) / 2 log(c/d))^2)      the most that goes over between two coupled levels (CoupledOscillators.how_far)
  phase      2 pi k / log(a/b)                        whole turns of a relation, k = 1..50
  neighbour  log(1 + 1/n) / log(1 + 1/m)              detunings of neighbouring whole numbers, n up to 300000, m up to 300
  volume     (a/b) pi^n                               a share of the phase volume of n modes, n = -6..6 (6 pi^5, Lenz 1951, is one)
For each form and number, the best match is scored by how many such matches luck gives: 2 * max(miss, uncertainty) / (the local gap
between values of the form), over every choice of the second slot. Then the same is done with the primes moved off the whole numbers by a
fixed rule (or n moved, for 'neighbour'), once for each backdrop. p is the share of backdrops that do as well as the primes.
Held out: for each number, the form is chosen by its p on the other five alone, and its p on the held-out number is reported."""
import sys, math, bisect, argparse, itertools, json
from multiprocessing import Pool
PR = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]; BD0 = 0; EXP = {2: 3, 3: 2, 5: 2}; PHI = 0.6180339887498949
NAMES = ["inverse fine-structure constant", "proton-electron mass ratio", "muon-electron mass ratio", "tau-electron mass ratio",
         "neutron-proton mass ratio", "weak mixing angle"]
FORMS = ["rational", "ratio", "cancel", "transfer", "phase", "neighbour", "volume"]

def read(path):
    lines = open(path, encoding="latin-1").read().split("\n"); s = [i for i, l in enumerate(lines) if l.startswith("-----")][0] + 1; c = {}
    for l in lines[s:]:
        n = l[:60].strip()
        if n in NAMES: c[n] = (float(l[60:85].replace(" ", "").replace("...", "")), float(l[85:110].replace(" ", "")))
    return [(n,) + c[n] for n in NAMES]

def lists(k):
    k = k if k < 0 else k + BD0
    val = {p: float(p) if k < 0 else p + ((i + k + 1) * PHI) % 1 - 0.5 for i, p in enumerate(PR)}
    L = [math.log(val[p]) for p in PR]
    def rels(m, maxmodes):
        out = []
        for z in itertools.product(*[range(-EXP.get(p, 1), EXP.get(p, 1) + 1) for p in PR[:m]]):
            if 0 < sum(1 for e in z if e) <= maxmodes:
                f = sum(e * l for e, l in zip(z, L))
                if f > 1e-12: out.append(f)
        return out
    F = sorted(rels(len(PR), 99)); U = rels(8, 3)
    nb = lambda n: math.log1p(1 / (n if k < 0 else n + ((n + k + 1) * PHI) % 1 - 0.5))
    N = sorted(nb(n) for n in range(2, 300001)); M = [nb(m) for m in range(2, 301)]
    E = sorted(math.exp(f) for f in F)
    return {"rational": (E, [1.0], lambda x: (x, 1.0)),
            "ratio": (F, U, lambda x: (x, 1.0)),
            "cancel": (F, [u / (2 ** n - 1) for u in U for n in range(1, 21)], lambda x: (x, 1.0)),
            "transfer": (F, U, lambda x: (2 * math.sqrt(1 / x - 1), 1 / (x * x * math.sqrt(1 / x - 1))) if x < 1 else (None, 0)),
            "phase": (F, list(range(1, 51)), lambda x: (2 * math.pi / x, 2 * math.pi / x / x)),
            "neighbour": (N, M, lambda x: (x, 1.0)),
            "volume": (E, [math.pi ** -n for n in range(-6, 7)], lambda x: (x, 1.0))}

def chance(V, D, tau, x, dx):
    t0, der = tau(x)
    if t0 is None: return 1.0
    best = 1e300
    for d in D:
        t = t0 * d; tol = der * dx * d
        if t <= V[0] or t >= V[-1]: continue
        i = bisect.bisect_left(V, t); lo, hi = max(0, i - 6), min(len(V) - 1, i + 6); gap = (V[hi] - V[lo]) / (hi - lo)
        miss = min(abs(V[j] - t) for j in (i - 1, i) if 0 <= j < len(V))
        best = min(best, 2 * max(miss, tol) / gap)
    return min(1.0, best * len(D) * 2)          # every choice of the second slot is a try; x and 1/x are two

def run(a):
    k, consts, prs, bd0 = a; global BD0; PR[:] = prs; BD0 = bd0; T = lists(k); r = {}
    for f in FORMS:
        V, D, tau = T[f]
        r[f] = [min(chance(V, D, tau, x, dx), chance(V, D, tau, 1 / x, dx / x / x)) for _, x, dx in consts]
    return k, r

if __name__ == "__main__":
    ap = argparse.ArgumentParser(); ap.add_argument("codata"); ap.add_argument("--backdrops", type=int, default=500)
    ap.add_argument("--primes", type=int, default=37); ap.add_argument("--bd-offset", type=int, default=0)
    ap.add_argument("--jobs", type=int, default=16); ap.add_argument("--out", default="cross_out.json"); g = ap.parse_args()
    consts = read(g.codata)
    PR[:] = [p for p in range(2, g.primes + 1) if all(p % d for d in range(2, int(p ** .5) + 1))]; BD0 = g.bd_offset
    with Pool(g.jobs) as P: res = dict(P.imap_unordered(run, [(k, consts, PR[:], BD0) for k in range(-1, g.backdrops)]))
    json.dump({"consts": consts, "res": {str(k): v for k, v in res.items()}}, open(g.out, "w"))
    pr = res[-1]; B = [res[k] for k in range(g.backdrops)]
    p = {f: [(1 + sum(b[f][i] <= pr[f][i] for b in B)) / (1 + len(B)) for i in range(len(consts))] for f in FORMS}
    print(f"primes up to {g.primes}, backdrops {BD0}..{BD0 + len(B) - 1}. Each cell: luck count for the primes' best match, then p = share of backdrops as good (small p: the primes do better)")
    print(f"{'form':10s} " + " ".join(f"{n.split()[0][:12]:>19s}" for n, _, _ in consts))
    for f in FORMS: print(f"{f:10s} " + " ".join(f"{pr[f][i]:9.2g} p={p[f][i]:5.3f}" for i in range(len(consts))))
    print("\nheld out: the form chosen on the other five, and its p on this one")
    for h, (n, _, _) in enumerate(consts):
        sc = {f: sum(-math.log10(p[f][i]) for i in range(len(consts)) if i != h) for f in FORMS}; t = max(sc, key=sc.get)
        print(f"  {n:34s} chosen {t:10s} (score on the others {sc[t]:.2f})  p here {p[t][h]:.3f}")
