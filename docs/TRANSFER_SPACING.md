# When should a receiver spend its reserve?

A [receiver that reads immediately](TRANSFER_BANK.md) can complete as many reads as possible by every deadline and still make more mistakes than a receiver that waits. Consider two credits delivered together, room to save one, and four ticks to use them. Read on ticks 1 and 2 or on ticks 1 and 3. Both schedules cost two credits.

## A relationship that changes between observations

Take m independent fair signs. Each sign independently flips with probability u per tick, with 0 ≤ u ≤ 1/2. The target is their product. A read reveals the current product exactly. The receiver holds the most recent reading between probes. No other cues arrive. This example changes the target with clock time and charges one credit per read, replacing the earlier damage-dependent payment rule.

The product is independent of any proper subset of the current signs. Its one-tick correlation is p = (1−2u)^m by independence of the flip multipliers. At age a the probability that the held answer is correct is (1+p^a)/2, including a fresh read at age zero. This also maximises accuracy given the reading history because future flips are independent of the past.

Early reads give ages 0,0,1,2. Spaced reads give 0,1,0,1. The gain in mean accuracy is

    (p − p²)/8 = 1/32 − (p − 1/2)²/8.

The maximum is 3.125 percentage points at half retention. A frozen target and a fresh independent target each give zero gain. With u = 0.05 the largest gain over integer orders occurs at seven. The peak lies between orders six and seven in the continuous interpolation, and seven wins the direct comparison.

| Order | Read early | Space evenly | Gain in percentage points |
|---:|---:|---:|---:|
| 1 | 96.375% | 97.500% | 1.125 |
| 6 | 85.173% | 88.286% | 3.113 |
| 7 | 83.838% | 86.957% | 3.119 |
| 8 | 82.697% | 85.762% | 3.065 |
| 64 | 75.015% | 75.029% | 0.015 |

Absolute accuracy falls with order in this example. The peak measures the value of timing. The receiver is given access to the product and the calculation excludes the cost of forming it.

## General burst budget

Start empty with k positive credits on tick one, capacity b after payment and T positive ticks. Take a first reading immediately. At most min(k,b+1,T) readings fit, and any placement of the remaining reads up to this limit is feasible by saving the unspent credits that fit. Extra readings cannot hurt when value decreases with age.

Count a gap from a read up to but excluding the next read, with a final boundary just after tick T. For age value f and gap g write V(g) for the sum of f over ages 0 through g−1. For any q, decreasing marginal value gives

    V(g) ≤ V(q) + (g−q) f(q).

Sum over gaps. For a fixed number of reads and duration the right side is fixed. Choose q as the floor of duration divided by read count. Gaps of q and q+1 attain equality, so distributing the remainder evenly in this sense is optimal. For constant f other schedules tie.

**Reversal.** Redraw the sign independently after tick one and then freeze it. Early reads achieve perfect accuracy. Spaced reads average 7/8. Here the score depends on the location of a gap as well as its length. The equal-spacing result assumes a common value function across start times.

The [timing contest](TRANSFER_CONTEST.md) asks which schedules persist when readers compete for the same resource.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferSpacing.lean) proves the burst credit bound using TransferBank.Legal, the gap inequality and optimum for natural-valued scores, and the scaled two-read gain and peak. Rational scores on a finite horizon can use a common denominator. The stochastic interpretation and feasibility construction are on paper. The [exact checks](../checks/verify_transfer_spacing.py) compare 81,915 gap lists and scores through 14 ticks, enumerate the four-tick transition paths at 64 orders and check the reversal. Run `python3 -B checks/verify_transfer_spacing.py` at the root and `lake env lean Unification/Signalling/TransferSpacing.lean` in lean/mathlib with imports built.

This is a finite example in the age-of-information literature. See [Sun and Cyr on nonlinear freshness](https://arxiv.org/abs/1812.07241) and [Arafa and colleagues on random battery recharges](https://arxiv.org/abs/1802.01563). The example uses one known burst and instantaneous noiseless observations.

**Thesis.** A reserve lets a receiver choose when to attend. The value of that choice depends on the lifetime of the relationship it uses. These calculations do not explain how a population first acquires a reader or selects a correlation.
