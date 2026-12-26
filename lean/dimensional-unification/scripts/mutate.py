#!/usr/bin/env python3
"""Mutation testing of the statements of the core.

A theorem can be true and still say less than it seems to: a premise it never uses, a bound that holds with room to
spare, an equivalence whose two sides are each provable alone. This script changes the *statements* of the core one
place at a time and rebuilds. A change that the proofs still accept is a *survivor*, and each survivor is a place to
read.

What is changed (proofs are never touched):

* the headers of theorems, up to their `:=`;
* the bodies of definitions, and the terms of fields of a definition written with `where`, except proofs (`by`);
* the types of the fields of structures, which are the core's premises.

The operators: a relation is tightened, loosened or turned round (`≤` to `<` and `≥`, `=` to `≠`, `↔` to `∧`), a
connective or arithmetic operation is swapped, a numeral moves by one, a unary minus is dropped, a named hypothesis of
a theorem is removed, and a field of a structure is removed.

Each mutant is built with `lake build` on the targets, and is classed by where Lean's first errors fall:

* `killed`: an error outside the changed statement, usually in a proof. The statement mattered.
* `survived`: everything still builds. Read it: the change made the claim weaker (expected), or it made it stronger
  or dropped a premise and the proofs did not notice (a finding).
* `ill-formed`: the changed statement itself does not elaborate. It is left out of the score.
* `timeout`, `unknown`: no verdict.

The removal of a hypothesis or a field that survives means that nothing in the targets uses it.

Usage (run from the repository root, with Mathlib already built in `.lake/packages`):

    python3 scripts/mutate.py --list                 # print the mutants, build nothing
    python3 scripts/mutate.py --jobs 8               # run them all; resumes from --out
    python3 scripts/mutate.py --only Chain --limit 5 # a sample
    python3 scripts/mutate.py --report-only          # rewrite the report from --out

Each job builds in its own copy of the sources under `.lake/mutate/`, which shares `.lake/packages`. The working tree
is never changed.
"""

from __future__ import annotations

import argparse
import concurrent.futures as cf
import dataclasses
import hashlib
import json
import os
import queue
import re
import shutil
import subprocess
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_FILES = [
    "DimensionalUnification/Core/Heat.lean",
    "DimensionalUnification/Core/Horizon.lean",
    "DimensionalUnification/Core/Chain.lean",
]
DEFAULT_TARGETS = ["DimensionalUnification.Core.Chain"]
WORK = ROOT / ".lake" / "mutate"

# ---------------------------------------------------------------------------------------------------------------------
# Finding the statements


@dataclasses.dataclass
class Region:
    file: str
    kind: str  # theorem | def | def-field | structure-field
    name: str
    start: int  # offset of the text that may be changed
    end: int
    span_start: int  # the statement that an error inside counts as ill-formed
    span_end: int
    binders: list[tuple[int, int, str]] = dataclasses.field(default_factory=list)  # (start, end, name)


DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class)\s+(\S+)",
    re.M,
)
BOUNDARY_RE = re.compile(
    r"^(?:/--|/-!|namespace\b|end\b|section\b|variable\b|open\b|#|noncomputable section|@\[|"
    r"(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*(?:theorem|lemma|def|abbrev|structure|class|instance)\b)",
    re.M,
)
OPEN = "([{⟨⦃"
CLOSE = ")]}⟩⦄"


def mask_comments(text: str) -> str:
    """The same text with comments and strings blanked out (newlines kept), so offsets agree."""
    out = list(text)
    i, n, depth = 0, len(text), 0
    while i < n:
        if text.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif text.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            for k in range(i, j):
                if out[k] != "\n":
                    out[k] = " "
            i = j
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            for k in range(i, j):
                out[k] = " "
            i = j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            for k in range(i, min(j + 1, n)):
                if out[k] != "\n":
                    out[k] = " "
            i = j + 1
        else:
            i += 1
    return "".join(out)


def depth0_find(masked: str, start: int, end: int, needle: str) -> int:
    depth = 0
    i = start
    while i < end:
        c = masked[i]
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth -= 1
        elif depth == 0 and masked.startswith(needle, i):
            return i
        i += 1
    return -1


def word_find(masked: str, start: int, end: int, word: str) -> int:
    m = re.compile(rf"(?<![\w.']){re.escape(word)}(?![\w'])").search(masked, start, end)
    return m.start() if m else -1


def regions_of(rel: str, text: str) -> list[Region]:
    masked = mask_comments(text)
    starts = [m for m in DECL_RE.finditer(masked)]
    bounds = sorted({m.start() for m in BOUNDARY_RE.finditer(masked)} | {len(text)})
    out: list[Region] = []
    for m in starts:
        kind, name = m.group(1), m.group(2)
        dstart = m.start()
        dend = next(b for b in bounds if b > dstart)
        if kind in ("theorem", "lemma"):
            colon_eq = depth0_find(masked, m.end(), dend, ":=")
            if colon_eq < 0:
                continue
            r = Region(rel, "theorem", name, m.end(), colon_eq, dstart, colon_eq)
            # explicit hypotheses (h...) before the statement's colon
            i = m.end()
            while i < colon_eq:
                c = masked[i]
                if c.isspace():
                    i += 1
                    continue
                if c not in OPEN:
                    break
                depth, j = 0, i
                while j < colon_eq:
                    if masked[j] in OPEN:
                        depth += 1
                    elif masked[j] in CLOSE:
                        depth -= 1
                        if depth == 0:
                            break
                    j += 1
                group = masked[i : j + 1]
                gm = re.match(r"\((h\w*)\s*:", group)
                if gm:
                    r.binders.append((i, j + 1, gm.group(1)))
                i = j + 1
            out.append(r)
        elif kind in ("def", "abbrev"):
            where = word_find(masked, m.end(), dend, "where")
            colon_eq = depth0_find(masked, m.end(), dend, ":=")
            if where >= 0 and (colon_eq < 0 or where < colon_eq):
                for fm in re.finditer(r"^  (\w[\w']*)[^\n:]*?:=(.*)$", masked[where:dend], re.M):
                    fs = where + fm.start()
                    body_start = where + fm.start(2)
                    if fm.group(2).strip().startswith("by"):
                        continue
                    out.append(Region(rel, "def-field", f"{name}.{fm.group(1)}", body_start, where + fm.end(2),
                                      fs, where + fm.end(2)))
            elif colon_eq >= 0:
                by = word_find(masked, colon_eq, dend, "by")
                body_end = by if by >= 0 else dend
                out.append(Region(rel, "def", name, colon_eq + 2, body_end, dstart, body_end))
        else:  # structure / class: each field's type
            where = word_find(masked, m.end(), dend, "where")
            if where < 0:
                continue
            lines = []
            pos = masked.index("\n", where) + 1 if "\n" in masked[where:dend] else dend
            while pos < dend:
                nl = masked.find("\n", pos)
                nl = dend if nl < 0 or nl > dend else nl
                lines.append((pos, nl))
                pos = nl + 1
            fields: list[list[int]] = []
            for ls, le in lines:
                line = masked[ls:le]
                fm = re.match(r"^  (\w[\w']*)\s*:\s", line)
                if fm:
                    fields.append([ls, le, ls + fm.end(), fm.group(1)])
                elif fields and line.startswith("    ") and line.strip():
                    fields[-1][1] = le
            for ls, le, ts, fname in fields:
                out.append(Region(rel, "structure-field", f"{name}.{fname}", ts, le, dstart, dend))
    return out


# ---------------------------------------------------------------------------------------------------------------------
# Mutation operators


@dataclasses.dataclass
class Mutant:
    id: str
    file: str
    name: str
    kind: str
    op: str
    offset: int
    old: str
    new: str
    line: int
    span: tuple[int, int]  # in the mutated text

    def apply(self, text: str) -> str:
        return text[: self.offset] + self.new + text[self.offset + len(self.old) :]


SPACED = [  # (operator name, old, [new ...]); old must appear with a space on each side
    ("rel", " ≤ ", [" < ", " ≥ "]),
    ("rel", " < ", [" ≤ ", " > "]),
    ("rel", " ≥ ", [" > ", " ≤ "]),
    ("rel", " > ", [" ≥ ", " < "]),
    ("eq", " = ", [" ≠ "]),
    ("eq", " ≠ ", [" = "]),
    ("iff", " ↔ ", [" ∧ "]),
    ("logic", " ∧ ", [" ∨ "]),
    ("logic", " ∨ ", [" ∧ "]),
    ("arith", " + ", [" - "]),
    ("arith", " - ", [" + "]),
    ("arith", " * ", [" + "]),
    ("arith", " / ", [" * "]),
]
NUMERAL = re.compile(r"(?<![\w.'₀-₉])(\d+)(?![\w.'])")
UNARY_MINUS = re.compile(r"(?<=[\s(])-(?=[∑(\w])")
QUANT = re.compile(r"(?<![\w.'])(∀|∃!?)(?=\s)")


def mutants_of(region: Region, text: str, masked: str) -> list[tuple[str, int, str, str, tuple[int, int]]]:
    """(op, offset, old, new, span in the mutated text) for one region."""
    seg = masked[region.start : region.end]
    found = []

    def add(op, rel_off, old, new):
        off = region.start + rel_off
        delta = len(new) - len(old)
        found.append((op, off, old, new, (region.span_start, region.span_end + delta)))

    for op, old, news in SPACED:
        for mm in re.finditer(re.escape(old), seg):
            for new in news:
                add(op, mm.start(), old, new)
    for mm in NUMERAL.finditer(seg):
        n = int(mm.group(1))
        for v in sorted({n + 1, n - 1} - {-1}):
            add("num", mm.start(), mm.group(1), str(v))
    for mm in UNARY_MINUS.finditer(seg):
        add("neg", mm.start(), "-", "")
    for mm in QUANT.finditer(seg):
        swap = {"∀": "∃", "∃": "∀", "∃!": "∃"}[mm.group(1)]
        add("quant", mm.start(), mm.group(1), swap)
    for bs, be, bname in region.binders:
        lead = bs
        while lead > 0 and text[lead - 1] == " ":
            lead -= 1
        old = text[lead:be]
        found.append(("drop-hyp", lead, old, "", (region.span_start, region.span_end - len(old))))
    if region.kind == "structure-field":
        ls = text.rfind("\n", 0, region.start) + 1
        le = region.end + 1 if region.end < len(text) else region.end
        # keep a field's docstring with it
        dm = re.search(r"\n(  /--(?:(?!-/).)*-/\n)$", text[: ls], re.S)
        if dm:
            ls = dm.start(1)
        old = text[ls:le]
        found.append(("drop-field", ls, old, "", (region.span_start, region.span_end - len(old))))
    return found


def all_mutants(files: list[str]) -> list[Mutant]:
    out, seen = [], set()
    for rel in files:
        text = (ROOT / rel).read_text()
        masked = mask_comments(text)
        for region in regions_of(rel, text):
            for op, off, old, new, span in mutants_of(region, text, masked):
                if text[off : off + len(old)] != old:
                    continue
                mutated = text[:off] + new + text[off + len(old) :]
                key = hashlib.sha256((rel + "\0" + mutated).encode()).hexdigest()[:12]
                if key in seen:
                    continue
                seen.add(key)
                out.append(Mutant(key, rel, region.name, region.kind, op, off, old, new,
                                  text.count("\n", 0, off) + 1, span))
    return out


# ---------------------------------------------------------------------------------------------------------------------
# Building

ERROR_RE = re.compile(r"(?:^|\s)(?:error: )?(?:\./)*([\w/.\-]+\.lean):(\d+):(\d+):\s*error:?\s*(.*)$|"
                      r"^error: (?:\./)*([\w/.\-]+\.lean):(\d+):(\d+):\s*(.*)$", re.M)


def errors_in(output: str, workdir: Path) -> list[tuple[str, int, int, str]]:
    errs = []
    for m in ERROR_RE.finditer(output):
        g = m.groups()
        path, line, col, msg = (g[0], g[1], g[2], g[3]) if g[0] else (g[4], g[5], g[6], g[7])
        p = path
        w = str(workdir) + "/"
        if p.startswith(w):
            p = p[len(w):]
        errs.append((p, int(line), int(col), msg.strip()))
    return errs


def offset_of(text: str, line: int, col: int) -> int:
    pos = 0
    for _ in range(line - 1):
        nl = text.find("\n", pos)
        if nl < 0:
            return len(text)
        pos = nl + 1
    return pos + col


def lake_build(workdir: Path, targets: list[str], timeout: int) -> tuple[str, int | None]:
    try:
        p = subprocess.run(["lake", "build", *targets], cwd=workdir, capture_output=True, text=True,
                           timeout=timeout)
        return p.stdout + p.stderr, p.returncode
    except subprocess.TimeoutExpired as e:
        out = (e.stdout or b"") + (e.stderr or b"")
        return out.decode(errors="replace") if isinstance(out, bytes) else out, None


def prepare(n: int, targets: list[str], timeout: int) -> list[Path]:
    packages = ROOT / ".lake" / "packages"
    if not (packages / "mathlib").exists():
        sys.exit(f"no Mathlib in {packages}: run `lake build` in the repository first")
    WORK.mkdir(parents=True, exist_ok=True)
    ignore = shutil.ignore_patterns(".lake", ".git", ".worktrees", "docs", "papers", "target")
    dirs = []
    for i in range(n):
        d = WORK / f"w{i}"
        if d.exists():
            shutil.rmtree(d)  # our own scratch copy under .lake/mutate
        shutil.copytree(ROOT, d, ignore=ignore)
        (d / ".lake").mkdir()
        os.symlink(packages, d / ".lake" / "packages")
        dirs.append(d)
    print(f"baseline build in {dirs[0]} ...", flush=True)
    out, code = lake_build(dirs[0], targets, timeout * 3)
    if code != 0:
        sys.exit("baseline does not build:\n" + out[-4000:])
    for d in dirs[1:]:
        shutil.copytree(dirs[0] / ".lake" / "build", d / ".lake" / "build", symlinks=True)
    return dirs


def run_one(m: Mutant, workdir: Path, targets: list[str], timeout: int) -> dict:
    path = workdir / m.file
    original = (ROOT / m.file).read_text()
    mutated = m.apply(original)
    path.write_text(mutated)
    t0 = time.time()
    try:
        out, code = lake_build(workdir, targets, timeout)
    finally:
        path.write_text(original)
    errs = errors_in(out, workdir)
    if code is None:
        status = "timeout"
    elif code == 0:
        status = "survived"
    else:
        inside = [e for e in errs if e[0] == m.file and m.span[0] <= offset_of(mutated, e[1], e[2]) < m.span[1]]
        parse = any("unexpected token" in e[3] or "expected" == e[3][:8] for e in errs if e[0] == m.file)
        if inside or parse:
            status = "ill-formed"
        elif errs:
            status = "killed"
        else:
            status = "unknown"
    rec = dataclasses.asdict(m)
    rec.update(status=status, seconds=round(time.time() - t0, 1),
               errors=[f"{e[0]}:{e[1]}:{e[2]}: {e[3][:160]}" for e in errs[:3]])
    if status == "unknown":
        rec["tail"] = out[-1500:]
    return rec


# ---------------------------------------------------------------------------------------------------------------------
# Reporting


def context_line(rel: str, line: int) -> str:
    return (ROOT / rel).read_text().splitlines()[line - 1].strip()


def report(records: list[dict], total: int) -> str:
    by = Counter(r["status"] for r in records)
    scored = by["killed"] + by["survived"]
    lines = ["# Mutation testing of the core", ""]
    lines.append(f"{len(records)} of {total} mutants run. Killed {by['killed']}, survived {by['survived']}, "
                 f"ill-formed {by['ill-formed']}, timeout {by['timeout']}, unknown {by['unknown']}.")
    if scored:
        lines.append(f"Of the {scored} that elaborate and finish, {by['killed']} ({100 * by['killed'] / scored:.0f}%) "
                     "break a proof.")
    lines += ["", "| Where | Killed | Survived | Ill-formed |", "|---|---|---|---|"]
    table: dict[str, Counter] = defaultdict(Counter)
    for r in records:
        table[f"`{r['name']}` ({r['kind']})"][r["status"]] += 1
    for k in sorted(table):
        c = table[k]
        lines.append(f"| {k} | {c['killed']} | {c['survived']} | {c['ill-formed']} |")
    surv = [r for r in records if r["status"] == "survived"]
    lines += ["", "## Survivors", "",
              "Each is a change of a statement that every proof in the targets still accepts. A dropped hypothesis or "
              "field is unused there. A tightened conclusion, a turned relation or `↔` made `∧` means the statement "
              "says less than is proved. A loosened conclusion or a tightened premise is expected to survive.", ""]
    order = {"drop-hyp": 0, "drop-field": 1, "iff": 2, "quant": 3, "rel": 4, "eq": 5, "logic": 6, "num": 7,
             "arith": 8, "neg": 9}
    for r in sorted(surv, key=lambda r: (order.get(r["op"], 99), r["file"], r["line"])):
        old = r["old"].strip() or r["old"]
        if r["op"] in ("drop-hyp", "drop-field"):
            what = f"remove `{' '.join(old.split())[:120]}`"
        else:
            what = f"`{old}` → `{r['new'].strip() or '(nothing)'}`"
        lines.append(f"- **{r['op']}** `{r['name']}` ({r['file'].split('/')[-1]}:{r['line']}): {what}")
        if r["op"] not in ("drop-hyp", "drop-field"):
            lines.append(f"  `{context_line(r['file'], r['line'])[:150]}`")
    unk = [r for r in records if r["status"] in ("unknown", "timeout")]
    if unk:
        lines += ["", "## No verdict", ""]
        lines += [f"- {r['status']} `{r['name']}` {r['file']}:{r['line']} `{r['old'].strip()}` → `{r['new'].strip()}`"
                  for r in unk]
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------------------------------------------------


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--files", nargs="+", default=DEFAULT_FILES)
    ap.add_argument("--targets", nargs="+", default=DEFAULT_TARGETS, help="lake targets that must build")
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 2))
    ap.add_argument("--timeout", type=int, default=900, help="seconds per mutant")
    ap.add_argument("--only", help="regex on file, declaration name or operator")
    ap.add_argument("--limit", type=int)
    ap.add_argument("--list", action="store_true", help="print the mutants and stop")
    ap.add_argument("--out", type=Path, default=WORK / "results.jsonl")
    ap.add_argument("--report", type=Path, default=WORK / "REPORT.md")
    ap.add_argument("--report-only", action="store_true")
    args = ap.parse_args()

    ms = all_mutants(args.files)
    if args.only:
        rx = re.compile(args.only)
        ms = [m for m in ms if rx.search(m.file) or rx.search(m.name) or rx.search(m.op)]
    if args.limit:
        ms = ms[: args.limit]
    if args.list:
        for m in ms:
            print(f"{m.id} {m.file}:{m.line} {m.op:10} {m.name}: {m.old.strip()[:60]!r} -> {m.new.strip()!r}")
        print(f"{len(ms)} mutants", file=sys.stderr)
        return

    done: dict[str, dict] = {}
    if args.out.exists():
        for line in args.out.read_text().splitlines():
            if line.strip():
                r = json.loads(line)
                if r["status"] not in ("unknown", "timeout"):
                    done[r["id"]] = r
    todo = [m for m in ms if m.id not in done]
    ids = {m.id for m in ms}
    if not args.report_only and todo:
        print(f"{len(ms)} mutants, {len(todo)} to run, {args.jobs} jobs", flush=True)
        dirs = prepare(min(args.jobs, len(todo)), args.targets, args.timeout)
        free: queue.Queue[Path] = queue.Queue()
        for d in dirs:
            free.put(d)
        args.out.parent.mkdir(parents=True, exist_ok=True)

        def work(m: Mutant) -> dict:
            d = free.get()
            try:
                return run_one(m, d, args.targets, args.timeout)
            finally:
                free.put(d)

        with args.out.open("a") as f, cf.ThreadPoolExecutor(len(dirs)) as ex:
            for i, r in enumerate(ex.map(work, todo), 1):
                done[r["id"]] = r
                f.write(json.dumps(r, ensure_ascii=False) + "\n")
                f.flush()
                print(f"[{i}/{len(todo)}] {r['status']:10} {r['file'].split('/')[-1]}:{r['line']} {r['op']} "
                      f"{r['name']} ({r['seconds']}s)", flush=True)
    records = [done[i] for i in sorted(done) if i in ids]
    text = report(records, len(ms))
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(text)
    print(text)


if __name__ == "__main__":
    main()
