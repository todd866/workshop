#!/usr/bin/env python3
"""Try many pairs of oscillators held in contact.  python3 run.py OUT [--jobs J] [--n 8,10,12,14] [--seeds 0:1000] [--T 400]
A unit is one choice of modes (n, seed). It is run for primes and for the backdrop (the same numbers moved off the primes), for every
limit on the modes a relation may join (pairs, threes, ... , no limit), coupling fall-off l, supply S and start t0, and written as one file OUT/n<n>/s<seed>.tsv. Finished units are skipped, so it can be stopped
and started again. Only the standard library and gcc are needed."""
import argparse, os, subprocess, sys, re
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
TOPS = [2, 3, 4, 6, 99]; LS = [1, 0.75, 0.6]; SS = [4, 16, 64]; T0 = ["1e6", "5e6"]  # top: the most modes a relation may join; 2 is pairs only
PRIMES = [p for p in range(2, 180) if all(p % d for d in range(2, int(p ** .5) + 1))][:40]
COLS = "n seed kind top l S t0 A B undone held_first held_last modes_last across_last drift_first drift_last letgo_per_lock_last end".split()

def modes(n, seed):
    """2 sets of n/2 primes. Seed 0: the first n primes, in turn. Else n of the first 40, by a fixed rule."""
    if seed == 0: pick = PRIMES[:n]
    else:
        x, pool, pick = seed * 2654435761 % 2 ** 32, PRIMES[:], []
        for _ in range(n):
            x = (1103515245 * x + 12345) % 2 ** 31; pick.append(pool.pop(x % len(pool)))
        pick.sort()
    return pick[0::2], pick[1::2]

def off(ps, k):  # the backdrop: the same numbers, moved off the primes by a fixed irrational rule
    return ["%.6f" % (p + ((i + k + 1) * 0.6180339887498949) % 1 - 0.5) for i, p in enumerate(ps)]

def unit(a):
    n, seed, out, T, exe = a
    path = f"{out}/n{n}/s{seed:05d}.tsv"
    if os.path.exists(path): return 0
    A, B = modes(n, seed); rows = []
    for kind, (a_, b_) in (("primes", (list(map(str, A)), list(map(str, B)))), ("backdrop", (off(A, 0), off(B, len(A))))):
        for top, l, S, t0 in ((a, b, c, d) for a in TOPS for b in LS for c in SS for d in T0):
                    if top > n and top != 99: continue
                    o = subprocess.run([exe, ",".join(a_), ",".join(b_), str(S), str(T), "0.3", t0, str(l), "0.004", str(top)], capture_output=True, text=True).stdout
                    r = [x.split() for x in o.split("\n") if re.match(r"\s+[1-8]\s+\d", x)]
                    if len(r) != 8: raise SystemExit(f"bad output n={n} seed={seed}: {o[:200]}")
                    f, e = r[0], r[7]; end = o.strip().split("\n")[-1].replace(" at the end:", "").strip()
                    rows.append([n, seed, kind, top, l, S, t0, ",".join(a_), ",".join(b_), "yes" if "exactly: yes" in o else "NO", f[1], e[1], e[3], e[8],
                                 f[4], e[4], "%.3f" % (float(e[6]) / max(1, float(e[5]))), end])
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path + ".part", "w") as h:
        h.write("\t".join(COLS) + "\n"); h.writelines("\t".join(map(str, r)) + "\n" for r in rows)
    os.replace(path + ".part", path); return 1

if __name__ == "__main__":
    ap = argparse.ArgumentParser(); ap.add_argument("out"); ap.add_argument("--jobs", type=int, default=os.cpu_count())
    ap.add_argument("--n", default="8,10,12,14"); ap.add_argument("--seeds", default="0:1000"); ap.add_argument("--T", default="400")
    g = ap.parse_args(); exe = os.path.join(g.out, "contact"); os.makedirs(g.out, exist_ok=True)
    cc = ["gcc", "-D_GNU_SOURCE", "-O3", "-o", exe, os.path.join(HERE, "contact.c"), "-lm"]
    if sys.platform == "darwin": cc.insert(1, "-DM_PIl=3.14159265358979323846L")  # a Mac has no long double pi; runs for the record are on Linux
    subprocess.run(cc, check=True)
    lo, hi = map(int, g.seeds.split(":"))
    todo = [(n, s, g.out, g.T, exe) for s in range(lo, hi) for n in map(int, g.n.split(","))]
    with Pool(g.jobs) as p:
        done = 0
        for k, d in enumerate(p.imap_unordered(unit, todo), 1):
            done += d
            if k % 50 == 0 or k == len(todo): print(f"{k}/{len(todo)} units, {done} new", flush=True)
