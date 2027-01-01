# When can local earnings identify a complementary partner?

Keep a pair for one more block if either member alone earned more than half the available supply. Randomly rematch everyone else. Under the [reserve rule](TRANSFER_PRECHARGE.md) this improves next-block gross capture whenever a positive fraction stay and the signal can flip. Requiring both members to have earned at least half instead can only lower capture or leave it unchanged.

The surplus rule also faces a price ceiling. The population gains at most **3/8 of a resource unit per retained pair** over one block. That cannot repay a fee of one half-unit at full opportunity cost.

## What does a reader need to know?

Each pair can collect eight half-units over four ticks. A reader with at least five knows its partner earned at most three. Next block the first reader can read early and the other will read in the middle or late. A single local surplus flag can therefore retain a complementary pair. This assumes either member can maintain contact, independently drawn future signal changes, a common recharge threshold and a large population. The rule is proposed here. Its evolutionary origin and individual incentives are open.

The comparison starts from any distribution of pair types before the earning block. Compare the resulting population with a complete random reshuffle of the very same next schedules. A finite realised sample can differ from the population prediction.

## Why the unattached pool matters

Write f for the flip probability in [0,1/2], p = 1−2f and H(y) = 2y_E² + y_M² + (1+p)y_L² for early, middle and late shares. Let R be the fraction of pairs retained and U = 1−R. Their endpoint shares are a and z respectively, with y = Ra+Uz. For R > 0 we have a_E = 1/2. The unattached pool has positive mass because a no-flip path leaves both readers at four.

In the [capture identity](TRANSFER_YIELD.md), schedules affect matching through the weighted probability of same-schedule pairs. Retained pairs contribute zero such matches. The population gain is therefore

    Δ = f [H(y) − U H(z)].

For every input pair, the unretained endpoints satisfy z_M ≤ 2z_E and z_L ≤ z_E in expectation. To check this, condition on zero to three independent fair redraw opportunities as in the reserve model. Count the endpoints of released pairs for each opportunity count, including all positions and outcomes. The inequalities hold separately in each count before normalisation and survive mixing. Thus H(z) ≤ 2z_E. Expanding H(y), the early cross term alone contributes 2RU z_E. It covers RU H(z), leaving at least R² H(a). Conversely, convexity gives H(y) ≤ R H(a)+U H(z). Hence

    f R²/2 ≤ Δ ≤ f R H(a) ≤ f R (3+p)/4 ≤ 3R/8.

If both readers must earn at least four to stay together, all retained pairs are early with early. Now the same-schedule cost is 2R+U H(z), at least H(y) by convexity. The sign reverses. At R = 0 both policies tie a reshuffle.

## Can the surplus pay for the bond?

Taking one half-unit from a payer with five or more still leaves four, enough to read early. The expenditure preserves the timing advantage but exceeds the upper bound on additional capture. If that last half-unit would have been discarded, its opportunity cost may be lower. This budget compares gross resources over one block and excludes costs saved by avoiding a partner search.

## Repeated encounters

Start all readers early. Iterate the deterministic pair distribution for 100 updates with a target made from seven independent signs flipping at 5% per tick. The table gives the next expected capture out of four. The final column compares each policy with shuffling its own current schedules. The policies have different histories.

| Policy | Pairs retained | Capture | Gain over own reshuffle |
|---|---:|---:|---:|
| Random | 0% | 3.60326 | 0 |
| Either above half | 22.13% | 3.63472 | +0.03470 |
| Both at least half | 52.00% | 3.48519 | −0.12935 |

In the middle row the one-block break-even price is about 0.157 units per retained pair. These trajectories do not prove convergence or a cumulative advantage from every initial mixture.

The [payer comparison](TRANSFER_PAYER.md) derives when the reader with a surplus would pay to keep its partner.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferBond.lean) checks the two local signals against every path, released-pool counts, lower-bound arithmetic, variance identity, price ceiling and preservation of the payer's timing. The expectation and matching argument is on paper. [Python](../checks/verify_transfer_bond.py) checks 2,754 exact policy comparisons and iterates six example orders. Run `python3 -B checks/verify_transfer_bond.py` at the root and `lake env lean Unification/Signalling/TransferBond.lean` in lean/mathlib with imports built.

**Thesis.** A resource transfer can supply a cue about future compatibility. The distinction between a gross benefit and a recoverable net benefit matters for explaining how persistent partnerships begin.
