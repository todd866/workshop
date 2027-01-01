# Can a well-tuned memory prevent a better code from spreading?

At a 1% chance of environmental switching per transfer, a reader tuned to detect four failures cannot improve by changing its memory alone or by changing its response table alone. This holds even if it can change the entire table in one step. Yet adding just one pattern and more than halving the mean memory length together can improve its performance.

## What counts as a successful change?

Use the [switching model](SWITCHING_READER.md) with histories independent conditional on the same present. Start after both populations have a convention. With partner mean contrast t, a reader with contrast D scores 1/2 + tD/4. Choose the sign of t to agree with the target rule and keep that sign during the comparison. In the negative convention rank readers by −D, in the positive by D. Every accepted step increases this oriented contrast and thus preserves the convention if it replaces the resident. The analysis does not explain which convention establishes first.

Each starting reader detects one of the eight words with the chosen sign. Its retention is already optimal for that word. One edit toggles one of the sixteen response entries. Compare two assumptions.

* **Edit first.** Require a strict improvement at the resident's memory length. After acceptance, tune retention for the new table before the next edit.
* **Joint change.** Test each new table at its own optimal retention. A coordinated change in the mean length can be large and has no separate cost here.

The [exact search](../checks/verify_reader_paths.py) follows every improving path until no improvement remains. Each cell counts singleton starts out of eight from which every such path reaches the target. In the remaining starts no improving path reaches it. Strict improvement in the optimised score prevents cycles.

| Switch probability | Target failure counts | Edit first | Joint change |
| ---: | --- | ---: | ---: |
| 0.0001 | 3 | 8 | 8 |
| 0.001 | 3 | 8 | 8 |
| 0.01 | 2 or 4 | 6 | 8 |
| 0.25 | 2 or 4 | 7 | 8 |
| 0.49 | Odd | 4 | 8 |
| 0.49 | Even | 1 | 8 |

## Where the obstruction comes from

At 0.01 the best positive singleton recognises four failures. Its optimal mean window is approximately 20,911.23 transfers. The best table recognising two or four failures at its own optimum has more than four times the contrast. At the singleton's optimum none of the 65,536 tables improves the score. Changing only the duration loses by strict optimality.

Adding the word 0011 to 1111 succeeds at mean length 10,102. Here 1 denotes a failed slot. No single edit succeeds at or above 10,103. The six possible additions with two failed slots have upper integer limits of 10,102 or 9,166 depending on their positions. The all-success addition loses even after tuning. Adding any odd word or deleting the original word removes the contrast. This brackets the upper edge for a continuous mean length. It does not imply every shorter window works.

## Verification and scope

Write a reader's oriented contrast as uL/[a+bL+cL²], where a and c are A and C from the switching model and b = 1−a−c. At an interior resident optimum L² = a/c, the cross-multiplied comparison reduces to X+YL. For opposite signs of X and Y the replay compares X²c and Y²a exactly. Joint changes use disjoint rational enclosures of the optimised scores or exact ties. The replay checks the integer endpoints and that each losing upper endpoint is already on the declining side of the candidate's curve.

[Lean](../lean/mathlib/Unification/Signalling/ReaderPaths.lean) checks the comparison identities, monotonic decline beyond the optimum and ranking by oriented contrast. The finite search is separate. The conclusions concern accessibility under strictly beneficial replacements with free retuning. Drift, simultaneous variation in both populations and the cost of shortening memory could change which paths are taken.

    (cd lean/mathlib && lake build Unification.Signalling.ReaderPaths)
    python3 -B checks/verify_reader_paths.py
