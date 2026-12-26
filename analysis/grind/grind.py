#!/usr/bin/env python3
"""The grinder: keeps the worker busy for good on searches for links between domains, with rules for what to try next.
python3 grind.py HOME        (HOME holds queue state, results and the ledger; run as a user service)

Families. Each has a list of tasks it would run next, made from what it has found so far. A task is run only once: its result file is the
record. Families run side by side, each with its share of the threads, at low priority, so other work on the machine comes first.
  masses    mass ratios of particles as (p/q) base^k alpha^m; composite against elementary; the base and the grammar widen round by round,
            and any task whose p is below 0.05 is run again with ten times the backdrops (dig).
  constants six fundamental numbers against forms from the Lean results (../constants/cross.py), more primes, then new backdrops.
  contact   two sets of modes held in contact (../in_contact/run.py), block after block of seeds.
  sync      a record with three directions carried by three prime modes: how often it synchronises (sync.py), longer each round.
Every finished task adds one line to ledger.tsv; any with p below 0.01 also goes to leads.txt."""
import os, sys, json, time, subprocess, threading, math
HOME = os.path.abspath(sys.argv[1]); HERE = os.path.dirname(os.path.abspath(__file__)); A = os.path.dirname(HERE)
NCPU = os.cpu_count() or 8
SHARE = {"masses": 0.3, "constants": 0.2, "contact": 0.45, "sync": 0.1}   # 23 Dec: sync is settled (primes generic, Khintchine), contact is what Required.lean needs: something has to couple       # a little over 1 on purpose: the machine is never left idle
BASES = ["pi", "e", "2pi", "zeta3", "gamma", "log2", "phi", "sqrt2"]
lock = threading.Lock()

def log(fam, tid, p, note):
    with lock:
        with open(f"{HOME}/ledger.tsv", "a") as h: h.write(f"{time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())}\t{fam}\t{tid}\t{p}\t{note}\n")
        if p is not None and p < 0.01:
            with open(f"{HOME}/leads.txt", "a") as h: h.write(f"{fam}\t{tid}\tp={p}\t{note}\n")

def done(path): return os.path.exists(path) and os.path.getsize(path) > 0

def masses_tasks():
    r = 0
    while True:                                          # rounds widen without end; within a round, every base
        M = [1, 2, 3][r % 3]; X = [1e-3, 1e-4, 1e-5][(r // 3) % 3]; Q = 12 * 2 ** (r // 9); K = 6   # coupling powers, then precision, then grammar
        for b in BASES:
            yield f"r{r:03d}_{b}_Q{Q}_M{M}_X{X:.0e}", {"base": b, "Q": Q, "K": K, "M": M, "maxrel": X, "backdrops": 300, "seed": r}
        r += 1

def run_masses(n):
    """Runs n tasks at once. A task whose p is below 0.05 is queued again with ten times the backdrops, ahead of new ones."""
    d = f"{HOME}/masses"; os.makedirs(d, exist_ok=True); gen = masses_tasks(); dig = []; live = {}
    def start(t, s):
        out = f"{d}/{t}.json"; json.dump(s, open(out + ".spec", "w"))
        live[t] = (subprocess.Popen(["nice", "-n", "15", "python3", "-I", f"{HERE}/masses.py", f"{HERE}/mass_width_2026.txt", out + ".spec", out + ".part"]), s)
    def finish(t, s):
        out = f"{d}/{t}.json"
        if not os.path.exists(out + ".part"): log("masses", t, None, "failed"); return
        os.replace(out + ".part", out); R = json.load(open(out))
        log("masses", t, R["headline_p"], f"rate {R['rate']} p_base {R['p_base']} p_contrast {R['p_contrast']}")
        if R["headline_p"] < 0.05 and s["backdrops"] < 30000:
            ds = dict(s, backdrops=s["backdrops"] * 10, seed=s["seed"] + 1000); dig.append((f"{t}_dig{ds['backdrops']}", ds))
    while True:
        while len(live) < n:
            t, s = dig.pop(0) if dig else next(gen)
            if done(f"{d}/{t}.json") or t in live: continue
            start(t, s)
        time.sleep(5)
        for t in [t for t, (p, s) in live.items() if p.poll() is not None]:
            p, s = live.pop(t); finish(t, s)

def run_constants(n):
    d = f"{HOME}/constants"; os.makedirs(d, exist_ok=True); r = 1
    while True:
        P = 41 if r == 1 else 43 if r == 2 else 47; B = 0 if r < 4 else (r - 3) * 500; t = f"round{r:03d}_p{P}_b{B}"; out = f"{d}/{t}.txt"
        if not done(out):
            with open(out + ".part", "w") as h:
                subprocess.run(["nice", "-n", "15", "python3", "-I", f"{A}/constants/cross.py", f"{A}/constants/codata2022.txt", "--primes", str(P),
                                "--bd-offset", str(B), "--backdrops", "500", "--jobs", str(n), "--out", f"{d}/{t}.json"], stdout=h, stderr=subprocess.STDOUT)
            os.replace(out + ".part", out)
            ps = [float(l.split()[-1]) for l in open(out) if "p here" in l]
            log("constants", t, min(ps) if ps else None, "held-out p: " + " ".join(map(str, ps)))
        r += 1

def run_contact(n):
    d = f"{HOME}/contact"; os.makedirs(d, exist_ok=True); b = 0; o = os.path.expanduser("~/.local/state/in-contact/out")   # the runs from before carry on
    while True:
        t = f"seeds{b:06d}"; mark = f"{d}/{t}.done"
        if not done(mark):
            subprocess.run(["nice", "-n", "15", "python3", "-I", f"{A}/in_contact/run.py", o, "--jobs", str(n), "--seeds", f"{b}:{b + 200}"],
                           stdout=open(f"{d}/log.txt", "a"), stderr=subprocess.STDOUT)
            s = subprocess.run(["python3", "-I", f"{A}/in_contact/sum.py", o], capture_output=True, text=True).stdout
            open(mark, "w").write(s or "empty\n"); log("contact", t, None, (s.split("\n")[0] if s else "no output"))
        b += 200

def run_sync(n):
    """Three directions synchronising: longer counts each round (1e8, 1e9, 1e10, ...), primes up to 47, then up to 97."""
    d = f"{HOME}/sync"; os.makedirs(d, exist_ok=True); r = 0
    while True:
        N = 10 ** (8 + r // 2); P = 47 if r % 2 == 0 else 97; t = f"r{r:03d}_N{N:.0e}_P{P}"; out = f"{d}/{t}.json"
        if not done(out):
            json.dump({"N": N, "P": P, "backdrops": 200, "seed": r, "jobs": n}, open(out + ".spec", "w"))
            subprocess.run(["nice", "-n", "15", "python3", "-I", f"{HERE}/sync.py", out + ".spec", out])
            if done(out):
                S = json.load(open(out))["summary"]; log("sync", t, None, json.dumps(S))
            else: log("sync", t, None, "failed")
        r += 1

if __name__ == "__main__":
    os.makedirs(HOME, exist_ok=True)
    fams = {"masses": run_masses, "constants": run_constants, "contact": run_contact, "sync": run_sync}
    def guard(name, f):
        while True:                                       # a family that fails waits a minute and starts again where it was
            try: f(max(1, int(NCPU * SHARE[name])))
            except Exception as e: log(name, "crash", None, repr(e)[:300]); time.sleep(60)
    th = [threading.Thread(target=guard, args=(k, v), daemon=True) for k, v in fams.items()]
    for t in th: t.start()
    for t in th: t.join()
