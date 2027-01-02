# Do prime sizes win when team size itself can mutate?

[Lean](ShellOpen.lean) · [Finite populations](check_shell_open.py) · [Longer runs](check_shell_long.py) · [Earlier fixed sizes](SHELL_INHERIT.md)

**Thirteen led all 16 finite populations at generation 500. At generation 2,000, fifteen still had a leader of size 13 and one had moved to 19.** The deterministic model also rules out permanent dominance by any fixed finite range of sizes. These observations concern different limits.

## Competition without a size ceiling

Start with four oscillators per team and zero persistence. Members compete for distinct phase slots. Teams compete for a common pool of daughter sites. Each intact copy inherits its parent's size and persistence index. With probability 0.01 each, increase size by one, decrease size by one, increase persistence by 0.1, or decrease it by 0.1. Otherwise leave both unchanged. Outward moves at size two and at persistence zero or one stay put. There is no upper size boundary. A size mutation supplies a functioning new ring at the minimum reset cost for that size. This is an optimistic assumption about reorganisation.

Use the earlier price-two bill with full subtraction and retries. Size $k$ gets offer

$$W_k=\frac{[k(k+1)-2H]_+}{1.05+1/k},\qquad H=\min\{h:\binom{h+1}{4}\ge k\}.$$

Starting at zero, draw a uniform nonzero stride modulo $k$. At each subsequent step reuse it with probability $p$ or draw a fresh uniform nonzero stride. All $k$ visited sites must be distinct, including the starting site. Expected raw yield is offer times success probability. No part of selection tests whether a size is prime.

## Finite results

Each generation samples 256 daughter teams. For each site propose parents proportional to their offers times abundance, reject incomplete walks and repeat until successful, then mutate. This implements proportional replacement conditional on successful copying. The number of teams is fixed. Total oscillator count and the number of failed attempts are unconstrained. The scheme models relative competition, without enforcing a fixed material stock or charging physical elapsed time. Size can increase by at most one per generation.

| Rule at generation 500 | Prime leaders out of 16 | Median share of teams of prime size | Median share at full persistence |
|---|---:|---:|---:|
| Uniform first stride | 16 | 97.07% | 99.22% |
| First stride always one | 8 | 36.72% | 98.83% |
| Persistence frozen at zero | 0 | 7.23% | 0% |

Leader means most frequent size, breaking ties toward the smaller size. The unit-stride leaders ranged from 36 to 42. All frozen runs stayed led by four. The longer baseline runs use the same seeds 0–15. Seed 1 ended led by 19. These are reproducible sample outcomes, with no inference of universal prime dominance.

## Why 13 can persist

At full persistence, stride $d$ visits $k/\gcd(k,d)$ sites, so success is the fraction of nonzero strides coprime to $k$. The implementation checks this shortcut against direct walks through size 100. A prime succeeds for every possible initial stride. Fixing the first stride at one gives every size complete coverage at full persistence.

| Size | Covering strides | Raw yield at full persistence |
|---|---:|---:|
| 12 | 4/11 | 46.84 |
| 13 | 12/12 | 152.63 |
| 14 | 6/13 | 82.31 |
| 15 | 8/14 | 117.70 |
| 16 | 8/15 | 124.64 |
| 17 | 16/16 | 265.15 |

Lean checks these stride counts and the strict valley comparisons after multiplying by the common 96% unchanged fraction. The comparison is restricted to full persistence. It does not establish an escape time or exclude routes through other persistence values.

## What happens without demographic sampling?

Use unnormalised deterministic masses. At every finite generation only finitely many sizes are reachable. A ten-step sequence can reach full persistence at size four, and every larger size at full persistence is then reachable by successive births. Even stride one alone gives success at least $1/(k-1)$. Since $H\le k+2$, unchanged offspring yield at least $k/4$ for $k\ge4$ at full persistence. Even composite sizes suffice for arbitrarily high rates.

Write $T_t$ for total mass. If $T_{t+1}/T_t$ were eventually bounded by $A>0$, a reachable even size $k>8A$ would eventually double its share every generation, an impossibility. Thus arbitrarily late growth ratios exceed every prescribed bound. The mass $B_{t+1}$ through a fixed size $K$ can come only from sizes through $K+1$, so $B_{t+1}\le (K+1)(K+2)T_t$. Consequently

$$\liminf_{t\to\infty} B_t/T_t=0.$$

Lean proves the lower bound and the arbitrarily late small-share result under the stated mass and locality inequalities. Applying them to the mutation law, including the positive founding path, is a written argument. The theorem permits returns and says nothing decisive about the combined share of all primes. Quadratic harvest with bounded effort drives the escape. The model supplies the ring, receiver, mutation machinery and harvest law.

## Reproduction

From the Workshop root with Mathlib built, using Python 3.12.3 for the reported seeds

~~~sh
python3 -B checks/cut-readout/check_shell_open.py
python3 -B checks/cut-readout/check_shell_long.py
cd lean/mathlib
lake env lean -j1 -DwarningAsError=true ../../checks/cut-readout/ShellOpen.lean
~~~
