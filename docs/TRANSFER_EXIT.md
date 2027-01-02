# Will receivers keep sharing after they see their own returns?

Two receivers can retain most of the [pooling benefit](TRANSFER_INSURANCE.md) without long-term commitment if they accept an exchange that helps one member and leaves the other indifferent. Requiring both to gain strictly eliminates the benefit in this example.

| Agreement | Expected full search authorisations per member over 100 encounters |
|---|---:|
| Separate accounts | 48.21 |
| Binding pool | 88.90 |
| Renew before each draw | 88.92 |
| Renew after both outcomes, accept if neither loses | 87.68 |
| Renew after both outcomes, require two strict gains | 48.21 |
| Allow ties only at equal private balances | 48.21 |

## What one participant can refuse

Start with 270 ticks each. Use independent draws, no coordination fee and the same search thresholds, 45 and 198 ticks. The [rare-member objective](TRANSFER_SOLVENCY.md) counts expected full searches. Unused balances have no terminal value. Exit means keeping separate accounts forever under the same search policy. Both must consent. We specify how indifference is resolved. The model does not select that convention.

Joint balances are shared equally. After a draw the members see both results. On exit each clips its own balance to capacity. On renewal they average the two balances before clipping. Starting from a common balance, integer increments keep this average on a half-tick grid. For advance renewal the parties decide before seeing the draw and commit to that round only.

## How a tie changes the next decision

With two encounters left, one member can hit immediately and the other miss three times at stock three. Starting full, their balances before clipping are 342 and 72. Exit leaves 270 and 72. Sharing leaves 207 each. The first member gets the final full search either way. The second gets it only by sharing. This is a tie in continuation value for one member despite unequal balances.

The same logic applies backwards. At each outcome compare the shared continuation value with both private alternatives. If either vetoes, each takes its private alternative. With strict consent the calculation never finds a shared continuation better than both alternatives, at any balance or horizon checked. Allowing ties only when private balances match also reproduces separate values throughout. Under weak consent the value of future opportunities to share can make continuation attractive earlier.

The [mixed comparison](TRANSFER_MIXED_CONSENT.md) puts the two consent rules in the same pair.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferExit.lean) proves individual protection under a veto, the tie comparison and a sufficient condition for strict exit when private value increases with balance and future pooling adds nothing. The [exact checker](../checks/verify_transfer_exit.py) directly tests the continuation comparisons without assuming monotonicity. It uses integer backward induction for 541 common balances at each of 100 horizons and checks the separate and binding values against forward propagation. The numerical instance is outside Lean.

    python3 -B checks/verify_transfer_exit.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferExit

**Thesis.** The first act supporting a common receiver may cost its contributor no future use of its own receiver. This depends on what the member values. A price on leftover stock could remove that indifference.
