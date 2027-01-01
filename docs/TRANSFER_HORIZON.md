# Does a partnership that pays tomorrow still pay over time?

In the [broad convention](TRANSFER_CONVENTION.md) a reader earning five half-units should pay to keep its partner if it values the next block alone. At the same fee of 0.0945, valuing the next two blocks reverses that decision. If all readers adopt the long-run private optimum, the population earns less.

## Who changes behaviour?

Hold the resident population at its fixed distribution with flip probability 1/4. The narrow population pays after earning six half-units. The broad population pays after five or six. One focal reader is too rare to affect the distribution of available partners. It can use either action after five or six. The other reader can independently maintain contact. The fee is an opportunity cost and paying from surplus leaves the payer early. All payoffs are in whole resource units.

A [five earner](TRANSFER_PAYER.md) knows its partner will next read in the middle. Paying now fixes the next ordered pair at early and middle. Leaving draws a new partner. Even when staying raises the next expected intake, it changes the distribution of subsequent reserves and contacts. Backward optimisation, with no reason to pay on the last block, gives the following net advantages of paying now. The current receipt is already in hand.

| Future blocks | Narrow residents | Broad residents |
|---:|---:|---:|
| 1 | −0.001999 | +0.001983 |
| 2 | −0.008213 | −0.004651 |
| 3 | −0.008587 | −0.005662 |
| 6 | −0.008770 | −0.005973 |

## A conflict between individual and collective returns

Long-run expected net intake per focal reader per block at the same fee, rounded to six places.

| Focal payment rule | Narrow residents | Broad residents |
|---|---:|---:|
| Never | 1.805270 | 1.807908 |
| Five only | 1.804748 | 1.807620 |
| Six only | 1.807262 | 1.810701 |
| Five and six | 1.806657 | 1.810306 |

A rare reader that switches from broad to narrow among broad residents gains more than 0.00039 per block. Compare the two uniform populations instead. Doubling each resident's return to count both partners gives the broad population more than 0.006 extra per pair. This compares endpoints. It does not establish the course of invasion, reproduction or fixation.

## Where each rule pays

The following closed fee intervals certify an optimal long-run response against a fixed resident rule. The gaps of width 0.00001 are unresolved here.

| Residents | Five and six | Six only | Never |
|---|---|---|---|
| Narrow | 0 to 0.08553 | 0.08554 to 0.15105 | 0.15106 to 0.5 |
| Broad | 0 to 0.08837 | 0.08838 to 0.16249 | 0.16250 to 0.5 |

Thus both conventions are stable against a rare reader seeking higher long-run average intake throughout 0.08554 to 0.08837. At 0.0945 both are still strict one-block replies to themselves, but only narrow is a long-run reply to itself.

## How the bounds work

Use the nine ordered pairs of reading times as states. For each path of three flips add the focal intake less its own fee to the value of the next ordered pair. On release, average the next partner's value over the resident pool. Take the expectation over paths. Write T for this update under a fixed focal policy.

For any trial continuation vector h, the minimum and maximum entries of T h − h bound long-run average intake. Summing expected increments cancels the intermediate continuation values, and the bounded endpoint difference vanishes on division by duration.

In every state both readers earn four half-units each on the no-flip path of probability 27/64. Both readers then release and the focal reader starts early. Hence all rows share a common transition mass of at least 27/64. Removing that common part contracts the range of differences between continuation vectors by at least that fraction. On vectors modulo constants this gives a unique relative value. Its difference from a trial vector has range at most 64/27 times the range of the trial residual.

After an eligible receipt the decision changes only the next partner. For five compare the value of an early reader with a middle partner against its fresh-match average plus the fee. For six use a late partner. The residual bound controls the error in each comparison. If both decisions maximise continuation value, telescoping also bounds every competing history-dependent policy from above, even with access to the full state. A fixed policy's relative value is affine in the fee because its transition law is fixed. Checking both endpoints therefore covers each listed interval.

The [population contraction](TRANSFER_CONVENTION.md) bounds the error after eight updates by the next residual divided by one minus the contraction coefficient. The fresh-pool error in total variation is at most 8/5 times this bound since released mass is at least 5/8. Multiply the pool error by the range of h to bound each release expectation. For the finite horizon, accumulate this error at every backward step since maximisation is nonexpansive in the maximum norm.

The [frequency comparison](TRANSFER_PREVALENCE.md) extends the rare-reader test to every stationary mixture.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferHorizon.lean) checks the common reset, the two eligible transitions, scaled residual arithmetic, telescoping and the one-to-two-block reversal at the rounded broad pool (0.66623, 0.21192, 0.12185). The [checker](../checks/verify_transfer_horizon.py) bounds the actual resident pool, finite decisions, long-run returns and fee intervals with fractions. Floating point proposes trial vectors only. The contraction and optimality arguments above are on paper. Run `python3 -B checks/verify_transfer_horizon.py` at the root and `lake env lean Unification/Signalling/TransferHorizon.lean` in lean/mathlib with imports built.

**Thesis.** Copying a partnership convention can preserve a collective advantage even when a reader with a longer horizon would privately benefit from abandoning part of it. The sign and scale here depend on the specified recharge and rematching rules.
