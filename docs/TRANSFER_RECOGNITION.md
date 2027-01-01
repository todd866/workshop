# Can recognition pay for itself as shared sources grow?

A perfect reader that charges 1% on each consultation stops paying at eight sources. A reader that misses half the duplicates but charges 5% only on a true alarm can keep paying at every pool size above one. In this example, even a small false alarm rate changes the long-run outcome.

## When to consult

Keep the [two probes](TRANSFER_PROVISION.md) and source price 1/8. Families know the current count k. Before the two draws each family chooses whether to subscribe. A subscription removes fraction r of its recruitment budget. An alarm removes fraction h of the remainder whether or not the family acts. Opening then costs 1/8 of what remains. Conditional on a duplicate the alarm probability is t. On distinct draws it is f, with 0 ≤ f ≤ t ≤ 1. Errors are fresh and independent of funding. The family maximises immediate expected offspring and declines a subscription on a tie.

At k = 1 the family already knows the draws coincide and opens without consulting. At k ≥ 2 its best free action is to decline the purchase. Scale expected output by 512k after cancelling the common positive class factor. The two contributions to the free score are 384 for duplicates and 480(k−1) for distinct draws. Opening changes those numbers to 420 and 441(k−1).

Silence cannot justify opening since 36(1−t) ≤ 39(k−1)(1−f). Ignoring both messages cannot repay the fees. Thus a paid policy strictly improves on both free policies exactly when opening on an alarm and declining on silence gives a positive margin

    (1−r)t(36−420h) − 384r − (k−1)[(1−r)f(39+441h)+480r].

A positive fixed fee or positive false alarm probability eventually ends consultation. With r = f = 0 and t > 0, the exact price condition is h < 3/35. The unscaled benefit then falls as 1/k but stays positive.

## A misleading early comparison

| Detection | False alarm | Fixed fee | Alarm fee | Mean sources at 100 families | First stopping count |
|---:|---:|---:|---:|---:|---:|
| 100% | 0 | 1% | 0 | 8.00 | 8 |
| 50% | 0 | 0 | 5% | 10.35 | None |
| 50% | 1% | 0 | 5% | 10.89 | 14 |
| 50% | 0 | 0 | 3/35 | 2.00 | 2 |

False alarms initially create additional sources. Later they outweigh the rare useful alarms, so the population stops expanding its pool. With a finite cap, fresh simultaneous outages eventually cause extinction in the model.

## What if the reader misses duplicates?

With no fixed fee or false alarms and an affordable alarm fee, the chance of a new source is t/k after the first two purchases. The waiting times have means k/t and variances at most k²/t². The same waiting-time argument gives K/√(2tN) → 1 in probability for N families and fixed t > 0.

The [founder survival comparison](TRANSFER_PROVISION.md) also extends. Let D count duplicate draws after the first two purchases. Then E[D] = (E[K]−2)/t and the second-moment increment gives E[K] = O(√N). Thus the chance of more than 1% of families lacking two distinct free draws is O(1/√N). Every remaining family has the previous growth margin. Expected overlap is at most 4N(1+E[D]) by the same two-probe count. The conditional variance and first-failure bounds still give a positive chance of indefinite survival in the uncapped model.

The [shared standby model](TRANSFER_STANDBY.md) splits maintenance costs and limits alarm deliveries.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferRecognition.lean) checks the free baseline, silence, decision comparisons, margin, alarm price and second-moment algebra. [Exact checks](../checks/verify_transfer_recognition.py) compare all four paid actions with both free actions in 594 settings and propagate six pool distributions through 100 families. Run python3 checks/verify_transfer_recognition.py and, under lean/mathlib, lake build Unification.Signalling.TransferRecognition. Growth limits and survival are on paper.

**Thesis.** A mechanism that draws resources only when a useful distinction occurs can remain worth operating as that distinction becomes rare. The model assumes free standby in that case. It leaves open how to pay for maintaining the apparatus between alarms.
