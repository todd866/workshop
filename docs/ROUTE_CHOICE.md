# Does finding the empty window pay?

The timing reader can avoid every encounter with an incumbent. A cheaper competitor that always visits the same window still earns more on average if it can use the empty window equally well. This changes the interpretation of the [competition result](READER_COMPETITION.md). That comparison kept the incumbent on its established route.

## From two signals to a collision

There are two windows, labelled +1 and −1. Residents start at +1. Two independent fair signs u and v each preserve (+1) or swap (−1) their window. The occupied window is therefore uv. The signs also drive the [two signal blocks](RELATIVE_INPUT.md), whose invariant readings multiply to 256uv for any pair of delays. Choosing the opposite sign always avoids the residents. Any policy using just u or just v matches the residents half the time because the hidden sign remains fair. A fixed window does equally well.

If windows coincide, two of three equiprobable encounter labels trigger a split of receipts. Otherwise there is no split. Thus a resident faces overlap 2/3, a fixed visitor 1/3 and the timing reader zero. The model assumes the signs driving movement also modulate the signal. It derives collisions conditional on that link.

## Give the simple competitor the same freedom

Hold residents fixed and compare rare visitors. Let t between zero and one be the fraction of ordinary receipts obtainable in the empty window. Assume moving there costs nothing extra and either window preserves the visitor's ability to earn its usual receipts, subject to this discount or the split. Receipts are population averages independent of the encounter label.

* The simple visitor earns zero net in the occupied window and 6t−4 in the empty one. Always choosing the first window gives an average of 3t−2.
* The established timing reader always chooses the empty one. It earns (19050/3569)t − 75825/14276 after the bill for operating and resetting its memory.

At full access these returns are 1 and about 0.0263 respectively. The simple visitor earns more for every common t. If it cannot break even, the timing reader loses even when allowed to mix visits to both windows with any fixed probability.

For the timing reader alone to earn a positive return against residents, its empty-window receipts must retain **more than 1011/1016** of their usual value while the simple visitor retains **at most 2/3**. This is a requirement on two different abilities to use the opportunity. Nothing here explains such a difference. The result concerns rare entrants against fixed residents. It does not predict the eventual distribution of windows once visitors become common.

**Biological interpretation.** A cell might anticipate a pause in competition perfectly. Compare it with a cell that visits at a fixed time and can exploit the same pause. Measuring the resources each can actually use during that pause matters as much as measuring the accuracy of the timing cue.

[Lean](../lean/mathlib/Unification/Signalling/RouteChoice.lean) proves the invariant choice, the one-sign count and the return comparisons. The [exact test](../checks/verify_route_choice.py) covers 512 signal and delay combinations, eight one-sign policies and 1,003 access levels.

    (cd lean/mathlib && lake build Unification.Signalling.RouteChoice)
    python3 -B checks/verify_route_choice.py
