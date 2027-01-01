# Can a transaction write its own repeat signal?

The [trial model](TRANSFER_TRIAL.md) gave the pair an exact reading of its settled balance. Suppose instead that the receiver sees only a refilled stock. Could ordinary spending make the sign of the transaction readable?

## An ordered reserve

Reuse the second [trade population](TRANSFER_PIVOTAL.md). Across all distinct cue pairs there are 190,095 repeat requests. Assign one reserve slot to each possible unit of backup expenditure. Each repeat user in an overloaded pair consumes one unit, starting from the front of the reserve. The unchanged population spends B = 42,935 units. After an exchange it spends B + D, where D is the change in population delay. Ordinary waiting cancels because trades preserve load on every cue.

Immediately refill all spent positions. Every reserve is now full. Probe once, before maturation. A fresh slot releases with probability 1/16 and a mature one with probability 1/2, independently as in the [illustrative readiness model](TRANSFER_AGE.md). The reader sees only the number released. Both the conversion of delay into expenditure and the ordered use of positions are assumptions.

Sample the n positions immediately before the usual stopping point B. The number still mature in that sample is

    min(n, max(0, −D)).

A saving leaves some of these positions untouched. An increase replaces them all. No process needs to compute the sign during replacement. The receiver does require a stable reference position. If both outcomes spend past the reference, the sample cannot separate them.

## Two trades with identical private changes

Give equal probability to D = −88 and D = +115. For n up to 88 the targeted positions are entirely mature in one case and entirely fresh in the other. The two full reserves differ in only 203 positions.

With uniform sampling without replacement, couple the same positions and the same random release draws in both histories. Each draw has probability (203/190095)(7/16) of producing different observations. The chance of any difference is at most n times that probability. A decision based on identical records must be wrong for at least one history. Thus even the best random-sample reader has accuracy at most 1/2 + n × 203 × 7/(32 × 190095).

| Probed positions | Targeted accuracy | Random accuracy |
|---:|---:|---:|
| 1 | 71.875% | 50.023% |
| 4 | 85.499% | 50.040% |
| 16 | 98.712% | 50.077% |
| 32 | 99.916% | 50.108% |
| 128 | 99.9999% | 50.215% |

## Does the signal improve a repeat decision?

Return to all 400 equally likely offers under [full pooling](TRANSFER_POOLING.md). Both readers know the two private cost changes. One also sees the release count after a first trial. For each possible observation it repeats if the conditional expected saving is positive. The first trial has already been paid for in both cases. These figures measure the additional return on one further opportunity with unchanged conditions.

| Targeted positions | Mean additional saving | Expected units released | Break-even cost per release |
|---:|---:|---:|---:|
| 1 | 0.05082 | 0.241 | 0.21104 |
| 4 | 0.12196 | 0.825 | 0.14778 |
| 16 | 0.19200 | 2.944 | 0.06523 |
| 32 | 0.20033 | 5.711 | 0.03508 |
| 64 | 0.19987 | 10.021 | 0.01995 |
| 128 | 0.19678 | 15.578 | 0.01263 |

The random count added less than 0.00000001 units at every tested size. Perfect advance knowledge would add 0.20461. The 32-position count recovers about 98% of this value. Expanding the band can dilute the signal of small savings because the reader sees a single total. A reader retaining the original count separately could always ignore the additional positions.

The [local calibration model](TRANSFER_SEEK.md) tests how a reader can locate the reference and when its probes erase it.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferWrite.lean) verifies the overwritten count, sign at the level of readiness, reference placement, mean release response and counting inequalities for the coupling bound. The [exact calculation](../checks/verify_transfer_write.py) uses independent release probabilities conditional on readiness and hypergeometric sampling for random positions. Run `python3 -B checks/verify_transfer_write.py` from the root and `lake env lean Unification/Signalling/TransferWrite.lean` in `lean/mathlib` with the import built.

**Thesis.** Turnover can leave a decision-relevant record in a full reserve. This example supplies the order and the reference. It does not explain how the reader locates that reference, what it costs to maintain the order, or how a real cell implements the accounting.
