# Which private reader can invade a sharing population?

A single binary cue earns the full private benefit of observing all five stocks. What that cue distinguishes depends on how much of the group's return each member shares. With individual returns, the profitable distinction is **either extreme versus the middle**. With half of returns pooled, it is **the highest stock versus all others**.

## Competition and payoff

Use the [private stock model](TRANSFER_SELF_STOCK.md) with P = 5000 and interim weight 1/45. Members in resident groups accept all exchanges. Place one rare variant in a group of 22. It observes a function of its initial stock and chooses which contacts to refuse before exchange starts. Each refused edge saves both parties their fees. The other members continue to accept all available contacts.

Compare expected scores under global competition across randomly formed groups in the rare limit. Take return to be a common baseline minus the specified imbalance losses and contact fees. A fraction r of each member's return goes into an equal group pool. The focal member's gain relative to full participation is

    (1−r) v + r g/22,

where v is its own change and g the sum of all 22 changes. This comparison assumes reproductive success affine in score with positive slope and a sufficient baseline. Before placement all resident positions have equal expected score. Thus the unconditional comparison with full participation also compares the variant with residents in unaffected groups. No reward for communication or penalty for refusing enters the score.

## The best refusal and its cost to others

Write z for expected squared standardised deviation given the initial reading. For declining one of the two fourth-round contacts and accepting everything else, the exact gains are

    v = 2500 − 2772 (21−z)/20
    g = 5000 − 12672 (21−z)/20.

Either side gives the same expectation. At r = 0, refusing only on stocks 2 and 6 earns **13.416** on average while reducing total group return by **724.846** in scaled loss units per group with one variant. A private sensing cost paid after pooling must be below 13.416 (rounded) for this strategy to invade. These units have no assumed conversion to heat or bits erased.

| Fraction pooled | Best stocks on which to refuse | Smallest cue attaining full payoff |
|---|---|---|
| Below 0.172418 | 2 and 6 | Extreme or middle |
| Between 0.172418 and 0.569985 | 6 | Highest or lower |
| Above 0.569985 | None | No cue needed |

The cutoffs are rounded. For each extreme the exact tie occurs at 22v/(22v−g) evaluated at its own z. At a tie either action works for that stock. The optimal private gain before sensing costs is the probability-weighted sum of the positive parts of the two mixed gains. At r = 1/2 it is 0.9544. An extra positive cost for distinguishing all five stocks favours the binary cue when it achieves the same return.

A fixed rule that always refuses on both extremes breaks even at r ≈ 0.289359. Testing that rule alone would miss the profitable switch to refusing only at six. A reader that groups the two extremes together can also stop refusing, but it cannot make this switch. Above the upper threshold a costless reader that always shares ties residents.

## Why another plan cannot do better

For every order, stock and nonempty refusal plan the group total decreases in conditional expectation. At zero pooling the exact search checks the private optimum for each stock. At full pooling all refusals lose. For each extreme, it also checks every plan at the tie between sharing and the single refusal. Differences between fixed plans are affine in r, so these endpoint checks cover every intermediate share. A cue cannot improve on choosing separately for each stock. One binary split attains that upper bound because the same refusal is optimal on all stocks where refusal pays.

The [frequency comparison](TRANSFER_FREQUENCY.md) accounts for several readers refusing in the same round.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferInvasion.lean) checks the gain threshold, interpolation of plan comparisons and the effect of combining cue classes. [Exact enumeration](../checks/verify_transfer_invasion.py) evaluates all 60 prefix-optimal orders and 1,023 nonempty plans per order at five stocks. It propagates all 22 basis inputs forward to measure group effects and compares the focal row with the backwards calculation. It checks all 15 binary partitions for the share or single-refusal decision at zero and half pooling. The rare-limit interpretation and the application of the conditional moment formula are on paper.

    python3 checks/verify_transfer_invasion.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferInvasion

**Thesis.** Sharing economic consequences can change the meaning of a minimal private signal. In this example a more selective code sustains a profitable deviation after the original one fails. The comparison assumes the alternative readers are available. It leaves open how they form, how pooling arises and what happens once several members respond.
