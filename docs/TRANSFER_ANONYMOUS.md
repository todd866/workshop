# Does sharing select for cooperation when partners are anonymous?

In this example a population can sustain extensive sharing while selection favours the stricter rule. The difference depends on what members know about their partners.

## A common estimate

Keep the [mixed consent game](TRANSFER_MIXED_CONSENT.md). W accepts a tie, while S requires a strict gain. Both see the outcomes and compare their own exit value with the same estimate for the proposed shared balance. They cannot see the partner's rule. At each remaining horizon and balance the estimate is one of three benchmarks.

* Private uses the value of continuing alone from that balance.
* Optimistic uses the value if both were W.
* Midpoint averages the two values.

These benchmarks are fixed throughout a partnership. They make no inference from earlier votes. Decisions use the estimate. Realised values follow the actual two rules, including any subsequent exit.

## What the receiver earns

Expected full search authorisations over 100 encounters, first letter focal, with full starting reserves:

| Benchmark | WW | WS | SW | SS |
|---|---:|---:|---:|---:|
| Private | 48.45246 | 48.20898 | 48.27271 | 48.20898 |
| Midpoint | 85.17552 | 85.14604 | 85.17552 | 85.14604 |
| Optimistic | 87.67679 | 87.63063 | 87.67679 | 87.63063 |
| Known rules | 87.67679 | 87.57397 | 87.58474 | 48.20898 |

At all three anonymous benchmarks WS = SS < SW for horizons 3 through 100. A single W therefore trails the average S in every finite population under uniform matching without self-pairing. With the private benchmark, WW > SW makes a sufficiently common W advantageous. With the other two, WW = SW exactly. The strict rule then leads at every finite mixed composition because its carriers are slightly more likely to meet W. In the infinite random-matching limit this latter difference vanishes.

## How much recognition changes the comparison

Suppose a public draw before the partnership reveals both rules with probability r. Otherwise members use the chosen anonymous benchmark. The draw is independent of type and costs nothing. In a three-member population at 100 encounters, the minimum r for a tie at the least favourable composition is approximately

| Anonymous fallback | Break-even recognition probability |
|---|---:|
| Private | 0.162% |
| Midpoint | 26.621% |
| Optimistic | 36.219% |

Above each cutoff W has a strict advantage at both mixed compositions. Each payoff difference is affine in r. We take the larger crossing among the initially negative differences. The small private cutoff reflects how much a mixed pair gains from recognition relative to the low private baseline. Nothing here shows that recognition itself evolves.

The [vote comparison](TRANSFER_VOTES.md) tests what partners can learn before exit.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferAnonymous.lean) proves a private-benchmark continuation identity, the rare-member comparison and the disclosure inequality. The [exact checker](../checks/verify_transfer_anonymous.py) compares expected and realised continuations on the 541-state balance grid, checks payoff equalities at full starting reserves and solves the two disclosure comparisons with rational arithmetic. The numerical results are outside Lean.

    python3 -B checks/verify_transfer_anonymous.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferAnonymous

**Thesis.** Observing a productive shared organisation does not identify the convention that selection maintains. A receiver may need to distinguish which partner it faces even when the material exchange looks nearly identical.
