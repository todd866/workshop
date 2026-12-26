#!/usr/bin/env python3
"""One task of the 'masses' family: do mass ratios of particles take the form (p/q) * base^k * alpha^m, and is that more so where one of
the two is composite (its mass mostly the energy of many modes together) and the other elementary?

python3 masses.py PDG_TABLE SPEC_JSON OUT_JSON
SPEC: {"base": "pi", "Q": 12, "K": 6, "M": 2, "backdrops": 300, "seed": 0, "maxrel": 1e-3}

Each ratio r = m_i / m_j (> 1), with its error. For each (k, m) and each level of simplicity (denominators and numerators up to 1, 2, 3, 4,
6, 8, 12, ... Q), the nearest p/q to r / (base^k alpha^m) is found. Its luck: (how many forms are at least this simple) * 2 * max(miss,
error) / 16, as if values were spread evenly in log over 16 e-folds. A pair's luck is the least over all of these.
Classes: CE (composite over elementary or the other way), CC, EE. The rate of a class: the share of its pairs with luck below 0.05.
Two comparisons, both ranks and neither a gate: (1) the base replaced by other numbers near it (backdrops), so: does this base matter?
(2) which particles count as elementary shuffled, so: is the CE rate higher than the EE rate for a reason?"""
import sys, json, math, bisect, random
ALPHA = 1 / 137.035999177
BASES = {"pi": math.pi, "e": math.e, "zeta3": 1.2020569031595942, "gamma": 0.5772156649015329, "log2": math.log(2),
         "sqrt2": math.sqrt(2), "phi": (1 + 5 ** .5) / 2, "2pi": 2 * math.pi}

def read(path, maxrel):
    P = []; seen = set()
    for l in open(path, encoding="latin-1"):
        if l.startswith("*") or len(l) < 108 or not l[33:51].strip(): continue
        ids = [int(x) for x in l[:32].split()]; m = float(l[33:51]); ep = abs(float(l[52:60] or 0)); en = abs(float(l[61:69] or 0))
        if m <= 0: continue
        rel = max(ep, en) / m
        if rel > maxrel: continue
        name = l[107:124].strip()
        if name in seen: continue                                      # one charge state of each: ratios between charge states are near 1
        seen.add(name); P.append((name, m, rel, abs(ids[0]) >= 100))   # PDG numbers from 100 up are hadrons: composite
    return P

def levels(Q):
    L, q = [], 1
    while q < Q: L.append(q); q = q * 3 // 2 if q >= 4 else q + 1
    return L + [Q]

def grammar(Q, K, M):
    lv = levels(Q); fr = {}
    for b in lv:
        fr[b] = sorted({p / q for p in range(1, b + 1) for q in range(1, b + 1) if math.gcd(p, q) == 1})
    cx = sorted(math.log2(p * q) + abs(k) + 2 * abs(m) + 1 for p in range(1, Q + 1) for q in range(1, Q + 1) if math.gcd(p, q) == 1
                for k in range(-K, K + 1) for m in range(-M, M + 1))
    return lv, fr, cx

def luck(r, err, base, G, K, M):
    lv, fr, cx = G; best = 1.0; lb = math.log(base); la = math.log(ALPHA); lr = math.log(r)
    for k in range(-K, K + 1):
        for m in range(-M, M + 1):
            t = math.exp(lr - k * lb - m * la)
            for b in lv:
                F = fr[b]
                if t > b * 1.5 or t < 1 / (b * 1.5): continue
                i = bisect.bisect_left(F, t)
                for j in (i - 1, i):
                    if 0 <= j < len(F):
                        x = F[j]; miss = abs(x / t - 1)
                        # the simplest p/q with this value
                        q = next(q for q in range(1, b + 1) if abs(x * q - round(x * q)) < 1e-9); p = round(x * q)
                        c = math.log2(p * q) + abs(k) + 2 * abs(m) + 1
                        n = bisect.bisect_right(cx, c + 1e-9)
                        best = min(best, n * 2 * max(miss, err) / 16)
    return best

def rates(L, cls, thr=0.05):
    out = {}
    for c in ("CE", "CC", "EE"):
        v = [l for l, k in zip(L, cls) if k == c]; out[c] = (sum(x < thr for x in v) / len(v)) if v else 0.0
    return out

def main():
    P = read(sys.argv[1], 1e-3); S = json.load(open(sys.argv[2])); P = read(sys.argv[1], S.get("maxrel", 1e-3))
    K, M, Q = S["K"], S["M"], S["Q"]; G = grammar(Q, K, M); base = BASES[S["base"]]
    pairs = [(i, j) for i in range(len(P)) for j in range(len(P)) if i != j and P[i][1] > P[j][1] * 1.02]
    def klass(i, j, comp): return "CC" if comp[i] and comp[j] else "EE" if not comp[i] and not comp[j] else "CE"
    comp = [p[3] for p in P]
    def all_luck(b): return [luck(P[i][1] / P[j][1], math.hypot(P[i][2], P[j][2]), b, G, K, M) for i, j in pairs]
    L = all_luck(base); cls = [klass(i, j, comp) for i, j in pairs]; R = rates(L, cls)
    rng = random.Random(S.get("seed", 0)); BR = []
    for _ in range(S["backdrops"]):
        while True:
            b = base * math.exp(rng.uniform(-0.15, 0.15))
            if abs(b / base - 1) > 0.01: break
        BR.append(rates(all_luck(b), cls))
    pb = {c: (1 + sum(br[c] >= R[c] for br in BR)) / (1 + len(BR)) for c in R}
    d0 = R["CE"] - R["EE"]; perm = 0; NP = 2000
    for _ in range(NP):
        c2 = comp[:]; rng.shuffle(c2); r2 = rates(L, [klass(i, j, c2) for i, j in pairs]); perm += (r2["CE"] - r2["EE"]) >= d0
    top = sorted(zip(L, pairs))[:20]
    res = {"spec": S, "particles": len(P), "pairs": len(pairs), "count": {c: cls.count(c) for c in ("CE", "CC", "EE")}, "rate": R,
           "p_base": pb, "p_contrast": (1 + perm) / (1 + NP), "headline_p": min(min(pb.values()), (1 + perm) / (1 + NP)),
           "top": [[round(l, 4), P[i][0], P[j][0], P[i][1] / P[j][1]] for l, (i, j) in top]}
    json.dump(res, open(sys.argv[3], "w"), indent=1)

if __name__ == "__main__": main()
