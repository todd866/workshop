#!/usr/bin/env python3
"""python3 sum.py OUT : one table for all finished units. Means over mode sets and starts, last eighth of each run."""
import sys, glob, csv, re
from collections import defaultdict
d = defaultdict(lambda: [0, 0, 0.0, 0.0, 0.0, 0.0]); bad = 0; files = glob.glob(sys.argv[1] + "/n*/s*.tsv"); hist = defaultdict(lambda: defaultdict(int)); long_ = []
for f in files:
    for r in csv.DictReader(open(f), delimiter="\t"):
        if r["undone"] != "yes": bad += 1
        k = (r["kind"], int(r["top"]), float(r["l"]), int(r["S"])); v = d[k]; h = float(r["held_last"])
        v[0] += 1; v[2] += h; v[3] += h * float(r["modes_last"]); v[4] += h * float(r["across_last"]); v[5] += float(r["letgo_per_lock_last"])
        for m, dr, life, z in ((int(a), float(b), float(c), z) for z, a, b, c in re.findall(r"\[(\S+?)\]\((\d+) modes, ([^,]+), (\d+)\)", r["end"])):
            if life >= 100:
                hist[(r["kind"], int(r["top"]))][m] += 1
                if r["kind"] == "primes": long_.append((dr, m, life, r["A"], r["B"], z, r["l"], r["S"]))
print(f"{len(files)} units, {sum(v[0] for v in d.values())} runs, not undone exactly: {bad}")
print("kind     top   l      S   runs  held  modes in each  across A and B  let go per lock")
for k in sorted(d):
    v = d[k]; h = v[2] or 1
    print(f"{k[0]:8s} {k[1]:3d} {k[2]:6.4f} {k[3]:3d} {v[0]:6d}  {v[2]/v[0]:4.2f}  {v[3]/h:5.2f}  {v[4]/h:5.2f}  {v[5]/v[0]:5.2f}")
print("\nrelations still held at the end after 100 units or more, by the number of modes they join")
for k in sorted(hist):
    t = sum(hist[k].values()); print(f"{k[0]:8s} top={k[1]:2d} n={t:6d} : " + " ".join(f"{m}:{c/t:.2f}" for m, c in sorted(hist[k].items())))
print("\nleads: the 15 held relations nearest to resonance (primes)")
for x in sorted(set(long_))[:15]: print("  drift %.2g, %d modes, held %d | A %s | B %s | %s | l %s S %s" % x)
