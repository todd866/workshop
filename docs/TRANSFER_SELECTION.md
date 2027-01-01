# Can the shortage response spread through earnings alone?

At 1% background turnover, all 289 inherited [response rules](TRANSFER_TURNOVER.md) earn exactly nine credits per round before financing and extra attempts. A group can spend much more time protected than its neighbour and have exactly the same mean income. The economic difference appears when access to backup carries a price.

## The bill

Assume long-lived groups and continuing credit. Each group inherits two actions, one for a shortage and one for a background event. A round without a shortage has a 1% chance of a background event. The group uses no working store. Each transaction has the same marginal law under any wiring. Over the six assignments the nine readers earn 54 credits in total, after the basic fee. Each assignment is equally likely.

A negative round requires a temporary advance. Return its principal and pay r per credit advanced. Each attempt beyond the first costs c, including failures. Pay financing and attempt costs at reproduction, outside the turnover mechanism. With B the stationary mean advance and E the stationary mean extra attempts per round, expected output is

    W = 9 − rB − cE.

No protection score enters W. If r and c vanish, selection by mean output cannot favour a rule. If only attempts cost money, one attempt in both cases wins. For r positive minimise B+xE where x = c/r. Comparing bills at any x is possible. Using W for reproduction requires positive outputs, which can always be arranged by scaling both prices down at fixed x.

## Which rule spreads?

All winning rules make one attempt at background events. For shortages they choose the following number of attempts and use a uniform lottery to resolve competing claims whenever more than one contact tries.

| Price ratio x, rounded boundaries | Attempts on shortage |
|---|---:|
| 0 to 0.02552 | 9 |
| 0.02552 to 0.17432 | 8 |
| 0.17432 to 0.39367 | 7 |
| 0.39367 to 0.71471 | 6 |
| 0.71471 to 1.17761 | 5 |
| 1.17761 to 1.82394 | 4 |
| 1.82394 to 2.67054 | 3 |
| 2.67054 to 3.66073 | 2 |
| Above 3.66073 | 1 |

At an exact boundary the adjacent rules tie. The [checker](../checks/verify_transfer_selection.py) intersects every pairwise linear inequality with x ≥ 0 using rational arithmetic. It repeats the comparison against only one-edit neighbours. An edit changes one response by one attempt, retaining its tie rule, or switches the tie rule at fixed size. Crossing from one to two allows either tie rule. The local and global winning intervals agree for every rule, including rules that never win. Hence any path taking strict improvements whenever available reaches a global winner in at most 288 accepted changes. This is a path result with no bound on time spent waiting for a mutation.

## Can the rule appear from an arbitrary starting mixture?

Take r = 1 and c = 0.1. All outputs are positive. Eight attempts after a shortage and one otherwise earn 7.736155 credits per round. The nearest rival tries seven and earns about 0.007092 fewer credits. The best rule blind to event type tries one each time. The winner earns 1.176217 more credits per round. This difference gives the break-even price of an additional constant sensing charge against that blind alternative.

Consider a deterministic population of groups. Each type produces offspring mass proportional to its stationary output. Each offspring copies its policy except with probability μ = 10⁻⁵, when it takes a uniform one-edit step. Normalise total mass after reproduction. The edit graph is connected and copying has positive probability. From any starting mixture the winner therefore has positive mass after finitely many generations.

Write W for the winning output, S for the best rival output and q for the ratio of all rival mass to winner mass. Ignoring incoming mutants to the winner gives

    q_next ≤ (S q + μW) / ((1−μ)W).

Since μW < W−S the affine upper bound contracts to μW/(W−S−μW). Thus the limiting lower bound on winner share is 1−μW/(W−S), above **98.9%**. This is the share inheriting a policy. Its network is protected only 69.13% of the time. The calculation assumes the stationary timescale for each type and gives no fixation guarantee for a finite population.

The [finite reserve comparison](TRANSFER_RATION.md) replaces stationary earnings with settlement after a short season.

## Verification

[Lean](../lean/mathlib/Unification/Signalling/TransferSelection.lean) checks the ledger identity, linear comparison, two-type increase, rank descent, mass inequality and fixed-point algebra. Python checks all income laws, exact winning intervals, neighbour comparisons, connectivity and the numerical concentration bound. The passage to the limiting lower bound is on paper. Run python3 checks/verify_transfer_selection.py and, in lean/mathlib, lake build Unification.Signalling.TransferSelection.

**Thesis.** The value of an economic distinction depends on the cost of carrying a loss across time. Here selection can act on how differently groups respond to that distinction. The menu, access to the shortage signal and the price of credit are assumed. Whether short-lived groups competing for finite shared backup recover the same rule remains open.
