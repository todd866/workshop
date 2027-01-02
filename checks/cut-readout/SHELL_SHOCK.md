# Can shocks select twelve instead of thirteen?

[Lean](ShellShock.lean) · [Experiment](check_shell_shock.py) · [Open size model](SHELL_OPEN.md)

**Twelve often led at 500 generations. Eighteen usually led at 2,000.** Both are between two primes. A temporary loss or gain of one oscillator makes either neighbouring prime the size of the working ring. A fixed nonzero stride then reaches every phase. The competition rules never test primality or reward a particular size.

## Why a local advantage can reverse

Keep the full-persistence yield $G_k$ from the open model. Independently on each reproductive opportunity, change operating size by one with probability $q$, equally likely up or down. The inherited size returns to its previous value before ordinary mutation. Expected intact output is

$$R_k(q)=(1-q)G_k+q(G_{k-1}+G_{k+1})/2.$$

At full persistence, 12 gains share against 13 before mutation precisely when

$$q>74230453609/119983782914 \simeq 0.618671.$$

Above that threshold 12 beats both 11 and 13. But **14 beats 12 at every shock probability**. In a shock they share the same contribution from 13, while 15 earns more than 11. Without a shock 14 also earns more than 12. This makes 12 a local peak separated from 14 by a poor intermediate size.

| Inherited size | Active sizes under certain shock | Mean intact output |
|---|---|---:|
| 12 | 11 or 13 | 129.78 |
| 13 | 12 or 14 | 64.58 |
| 14 | 13 or 15 | 135.16 |
| 18 | 17 or 19 | 299.45 |

Lean checks coverage counts, the rate comparison, relative share criterion and the local advantage of 18 over 17 and 19 at $q=1$. It also checks the product ordering for one shared gain and one shared loss at sizes 12–14 with no intervening mutation. The arithmetic mean applies to independently mixed opportunities. Shared weather across generations generally requires compounding the yields.

## Finite population experiment

Start 256 teams at inherited size four and persistence zero, with no upper size bound. In each generation sample 256 intact daughters. Parent and shock proposals are weighted by abundance, shock probability and the realized [resource offer](check_shell_open.py). Reject incomplete walks. Apply the previous four one-percent mutation proposals to inherited size and persistence. At the lower boundary sizes are clamped to two. The number of teams is fixed and the total number of oscillators can vary. Rejection sampling conditions on successful reproduction without a deadline.

The leader is the most frequent **inherited** size aggregated over the last 100 generations, ties to the smaller. Each row uses seeds 0–15. Temporary shocks are independent per opportunity, shared shocks affect the entire generation and carried shocks pass the changed size to offspring before mutation.

| Environment | Horizon | Leaders across 16 runs |
|---|---:|---|
| No shocks | 500 | 11 once, 13 fifteen times |
| Temporary, 50% | 500 | 19–31, most often 31 |
| Temporary, 75% | 500 | 18 fourteen times, 24 twice |
| Temporary, 100% | 500 | 12 thirteen times, 18 three times |
| Temporary, 100% | 2,000 | 12 once, 18 fifteen times |
| Shared, 100% | 500 | 12 nine times, 14 three times, 18 four times |
| Carried, 100% | 500 | 163–215, most often 193 |

With certain temporary shocks the median share at size 12 was 95.48% at the shorter horizon and zero at the longer one. Starting at full persistence instead, the number of runs led by 12 at generation 500 was 8 from size four, 9 from size twelve, and zero from size thirteen. Those starting at thirteen ended led by 18 fifteen times and 24 once.

These finite runs cannot establish a permanent equilibrium or a general preference for twin-prime neighbours. The model supplies restoration of the inherited size in the temporary case, a functional ring after resizing, quadratic resource harvest and no separate rebuilding bill. The threshold concerns a two-size comparison at full persistence. Size, persistence and competition with other teams all vary in the simulations.

## Reproduction

From the Workshop root with Mathlib built. The reported seeds used Python 3.12.3 on Linux.

~~~sh
python3 -B checks/cut-readout/check_shell_shock.py
python3 -B checks/cut-readout/check_shell_shock.py --followup
cd lean/mathlib
lake env lean -j1 -DwarningAsError=true ../../checks/cut-readout/ShellShock.lean
~~~
