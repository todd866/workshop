# How quickly can conditions change before memory stops helping?

The [three-state reader](READER_MEMORY.md) can lose to majority while another reader with exactly the same memory still wins. At a 2% chance of a change per trial, the original reader loses 0.029 percentage points. The best counter in the search gains 0.101 points. Both effects are small.

Each trial has a fresh fair source. Its four observations share that source. After updating the counter, the environment switches between x = 0 and x = 468 with symmetric probability h. The task is to predict the next source given the counter and the next three signs. Use the stationary joint distribution of environment and counter, with equal environment weights. At h = 0 average the two stationary experiments equally. This tests continuing change across trials. The earlier retention experiment varied whether the fourth sign shared the source within one trial.

## A limit for one bit

Consider a particular state of the reader. If it is more common in the first environment before the update, it must have been at least as common there immediately after the preceding update. Symmetric switching with h ≤ 1/2 can only narrow the difference. The update therefore brings net probability into that state in the first environment and takes it out in the second. These two inequalities bound the odds by the same 64/49 as in the fixed case. The argument works in reverse for the other ordering. At h = 1/2 the next environment is independent of the memory.

[Lean](../lean/mathlib/Unification/CellBio/Origins/Changing.lean) checks this argument for rational weights and time-independent two-state gates using the previous switch inequalities. In theorem `changing`, p and q are conditional state masses before updating, r and s after updating, n their common denominator and D the gate denominator including observation counts. At least one transition has positive weight. A frozen bit initially independent of the environment adds nothing.

## How far three states go

The search assigns each four-sign word a fixed step up, down or hold, clipped at the two ends. It allows the best decoder for each state and test triple. It excludes random steps, different step tables at different levels, jumps and external clocks.

| Switch probability per trial | Original gain in percentage points | Best gain in this class |
| ---: | ---: | ---: |
| 0 | 0.2150 | 0.2249 |
| 1% | 0.0796 | 0.1605 |
| 2% | −0.0286 | 0.1008 |
| 5% | −0.2520 | 0.0124 |
| 10% | −0.4550 | 0 |

The original decision loses its advantage near 1.71423%. One counter still wins up to 6.4739920%. Step up on 0011 and down on all eight words with odd parity. Hold otherwise. At the top use the odd rule, elsewhere majority. From 6.4739921% through 50% no counter in this class can beat majority. A better step table can thus tolerate substantially faster changes without adding memory. The search supplies the tables and evaluates them. It does not explain how a cell would acquire one.

## Check the boundary

The 16 training words fall into three groups of sizes 2, 8 and 6 by their probabilities in both environments. Allocating counts within each group gives 6 × 45 × 28 = 7,560 assignments. Counters with no up or no down step end in a fixed state or never move. Reflection leaves 3,611 cases to check.

[Python](../checks/verify_changing_reader.py) solves four linear balance equations for bottom and top probabilities conditional on each environment. It checks each solution against all six forward equations. For h below one half, invert the environment mixing matrix and put t = h/(1−2h). The added matrix has rank two, so multilinearity makes the determinant and each Cramer numerator at most quadratic in t. The determinant is positive at zero and cannot vanish because the active chains have a unique normalised stationary law. Fraction-free elimination returns the determinant-scaled probabilities.

Three exact evaluations recover each quadratic. For each state compare the gains from reversing majority on split or unanimous triples. At the upper bound every gain numerator, slope and second derivative is nonpositive. At the lower bound the winning numerator is concave and positive at both ends of the interval starting at zero. Thus the bracket covers a continuum of switch rates. This part is an arithmetic check with the degree argument above, separate from the Lean proof.

From the root with Python 3.10+ and Lean 4.36.0 run

```sh
python3 -B checks/verify_changing_reader.py
(cd lean/mathlib && export LEAN_PATH="$PWD" && for m in Triple Memory Changing
do
  f=Unification/CellBio/Origins/$m
  lean -o "$f.olean" "$f.lean" || exit 1
done)
```
