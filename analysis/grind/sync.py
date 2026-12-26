#!/usr/bin/env python3
"""One task of the 'sync' family. python3 sync.py SPEC_JSON OUT_JSON ; SPEC {"N": 1e8, "P": 47, "backdrops": 20, "seed": 0}
A record with three directions, carried by three prime modes p < q < r, stays synchronised over a count Q if, with its step chosen so
that p turns a whole number of times, q and r do too, to within c/Q of a turn (sync.c). For typical numbers, two directions manage this
again and again (the counts grow like log N), and three only finitely often: the sum of (2c/Q)^2 over Q converges, to about 6.6 c^2
(Khintchine). Every triple of primes up to P is run, and the same triples moved off the primes (backdrops), to rank whether primes
synchronise in three directions more often, or less, than numbers in general."""
import sys, json, subprocess, os, random, itertools
from multiprocessing import Pool
from decimal import Decimal, getcontext
getcontext().prec = 60
HERE = os.path.dirname(os.path.abspath(__file__)); EXE = os.path.join(os.path.dirname(os.path.abspath(sys.argv[2])), "sync_bin")
PHI = Decimal("0.6180339887498948482045868343656381177203")

def hexfrac(r):
    i = int(r); f = r - i; n = int(f * (Decimal(2) ** 128))
    return f"{n >> 64:x}", f"{n & (2 ** 64 - 1):x}", str(i)

def run(vals, N):
    l = [Decimal(v).ln() for v in vals]; a, b = l[1] / l[0], l[2] / l[0]
    o = subprocess.run([EXE, *hexfrac(a), *hexfrac(b), str(int(N))], capture_output=True, text=True, check=True).stdout.split()
    return {"three": list(map(int, o[1:5])), "two": list(map(int, o[6:10])), "littlewood": float(o[11]), "dirichlet": float(o[14]),
            "last_three_c1": int(o[17])}

if __name__ == "__main__":
    S = json.load(open(sys.argv[1])); N = int(float(S["N"]))
    if not os.path.exists(EXE): subprocess.run(["gcc", "-O3", "-o", EXE, os.path.join(HERE, "sync.c"), "-lm"], check=True)
    pr = [p for p in range(2, S["P"] + 1) if all(p % d for d in range(2, int(p ** .5) + 1))]
    T = list(itertools.combinations(pr, 3)); out = {"spec": S, "primes": {}, "backdrop": []}
    rng = random.Random(S.get("seed", 0)); U = []
    for k in range(S["backdrops"]):
        t = rng.choice(T); U.append([str(Decimal(x) + (((Decimal(i + k + 1 + S.get("seed", 0) * 1000) * PHI) % 1) - Decimal("0.5"))) for i, x in enumerate(t)])
    with Pool(S.get("jobs", 8)) as P:
        R = P.starmap(run, [([str(x) for x in t], N) for t in T] + [(u, N) for u in U])
    for t, r in zip(T, R): out["primes"]["%d,%d,%d" % t] = r
    out["backdrop"] = R[len(T):]
    P3 = [v["three"][2] for v in out["primes"].values()]; B3 = [v["three"][2] for v in out["backdrop"]]
    mp, mb = sum(P3) / len(P3), (sum(B3) / len(B3) if B3 else 0)
    out["summary"] = {"triples": len(T), "mean_three_c1_primes": mp, "mean_three_c1_backdrop": mb, "expected_generic_c1": 6.58,
                      "mean_two_c1_primes": sum(v["two"][2] for v in out["primes"].values()) / len(T)}
    json.dump(out, open(sys.argv[2] + ".part", "w"), indent=0); os.replace(sys.argv[2] + ".part", sys.argv[2])
