# Can two brief exposures leave a lasting response?

A single extra update between exposures changes the long-run response of an independent five-phase reader. Reusing a finite panel changes the answer. Both histories eventually lose their phase preference.

## Keep the reader fixed

Use the [phase vote](ECHO_REGENERATION.md) with survival 10/13. The learned phase has probability (1+4b)/5 and each alternative (1−b)/5. A fresh independent triple supplies each vote. The next bias is

    F(b) = 2b(6 + 3b − 4b²)/13
    13(F(b) − b) = b(4b − 1)(1 − 2b).

The derivative 12(1−b)(1+2b)/13 is nonnegative on [0,1]. Iteration stays between neighbouring fixed points. By the drift sign and continuity, starting below 1/4 leads to zero, starting above it leads to 1/2, and equality stays at 1/4.

At exposure, independently replace each reading with the cue with probability c. This maps bias b to c + (1−c)b. Start uniform. Give one exposure, run g ordinary updates, give the same exposure again and remove the cue. No parameter changes with experience.

For c = 1/6 the second exposure crosses 1/4 exactly when the preceding bias exceeds 1/10. The first exposure alone decays monotonically. Rounding each iterate outwards to millionths puts the lower endpoint after 19 updates above 1/10 and the upper endpoint after 20 below it. This brackets every integer gap.

| Ordinary updates between exposures | Bias after second exposure | Limiting bias |
|---:|---:|---:|
| 19 | 0.252111 | 0.5 |
| 20 | 0.249029 | 0 |

At strengths 3/20 and 1/5 the last successful gaps are 9 and 44. These counts depend on the parameters. Updates have no assigned physical duration.

## Reuse the readers

In a [finite panel](ECHO_RECURRENCE.md), each member samples three old members with replacement and updates simultaneously. Apply the cue after the vote and redraw on exposed rounds. The first exposure acts directly on independent uniform readings. Exact count propagation gives the expected bias below, with time measured from the second exposure.

| Readers | Gap | Immediately | 10 updates | 50 updates |
|---:|---:|---:|---:|---:|
| 5 | 19 | 0.171843 | 0.028452 | 0.000039 |
| 5 | 20 | 0.171056 | 0.028291 | 0.000039 |
| 9 | 19 | 0.180741 | 0.046691 | 0.000488 |
| 9 | 20 | 0.179225 | 0.046153 | 0.000483 |

At each unexposed update all N members redraw independently together with probability (3/13)^N. Couple two histories by sharing these redraws and all later random choices. The probability they still differ after t steps is at most (1−(3/13)^N)^t. By symmetry a uniformly initialised panel without cues has zero expected bias. Thus every fixed finite panel eventually forgets. This bound can be very loose.

## What would count as internalisation?

**Thesis.** Suppose a [protective response](DEFENSIVE_ECHO.md) subtracts b times a predicted waveform w. During a matched disturbance its squared residual changes by b(b−2)w². After withdrawal the correction alone contributes b²w². The persistent independent branch would therefore produce one quarter of the original squared waveform. This assumes a linear decoder acting on the distribution. Squaring a noisy individual response gives a different quantity.

A persistent correction can arise with fixed feedback strength. That observation cannot establish acquired rigidity. The independent tree needs fresh branches at each depth. The finite control shows why the source of those branches matters for any biological account.

## Reproduce

[Lean](../lean/mathlib/Unification/Signalling/EchoSpacing.lean) verifies the drift, exposure and residual identities and the two rounded endpoint comparisons. Run `lake build Unification.Signalling.EchoSpacing` in lean/mathlib. Monotonicity, enclosure validity, limits and coupling are arguments above. The [Python check](../checks/verify_echo_spacing.py) uses rational intervals at two resolutions and exact finite-state weights. Run `python3 -B checks/verify_echo_spacing.py` at repository root.
