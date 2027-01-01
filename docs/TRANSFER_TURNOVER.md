# How much does a reader gain from knowing the entire network?

With unavoidable turnover, the best fixed response to a shortage in this nine-contact example releases eight contacts. At other turnover events it releases one. This rule uses one bit about the current event. At 1% background turnover it keeps the group protected 69.13% of the time. A controller that sees the entire network and can choose from the same actions reaches 73.75%.

## Which events permit a change?

Use the [concurrent model](TRANSFER_CONCURRENT.md) with zero working storage and continuing backup. Each round choose the two positive sources uniformly and independently of earlier rounds. If the pooled balance loses credits, all nine contacts wait and there is one opportunity to change the network. Otherwise an opportunity occurs with probability e. Each opportunity requires at least one attempt. A group cannot suppress background turnover.

An action chooses a batch size from one to nine. Sample that many contacts uniformly without replacement. Each makes an independent random endpoint proposal. Resolve competing claims by rejecting ties or choosing a uniform winner at each contested vacancy. At size one these coincide, leaving 17 actions. Neither controller chooses individual targets. The performance measure is the long-run fraction of rounds in a [protected network](TRANSFER_NETWORK.md), one that covers every supply assignment. Continued funding separates this question from finite-budget survival.

## What one bit buys

For each e, compare all 289 deterministic pairs of actions, one for a loss and one for a background event. In every row the unique winner uses eight attempts with a lottery after a loss and one on a background event. The full controller may change its choice with the network.

| Background probability | Always one | Always nine with lottery | Best fixed pair | Full controller |
|---:|---:|---:|---:|---:|
| 0.1% | 86.09% | 81.55% | 95.68% | 96.48% |
| 1% | 38.73% | 31.12% | 69.13% | 73.75% |
| 5% | 12.13% | 8.98% | 31.83% | 38.24% |

The fixed-pair comparison excludes memory and randomisation between batch sizes. The full-information bound permits history and randomisation, subject to the same event timing and action menu. These three settings do not establish a universal best batch size.

## Why recovery speed can mislead

At 1% background turnover, always releasing nine with a lottery takes about 269 rounds to regain protection after an exit. Always releasing one takes about 949 rounds. Yet the first policy spends less time protected. Its background events break protection much more often.

A protected network has three vacant routes, all ending at the same source. Each has two eligible claimants and the pairs of claimants are disjoint. Filling any vacancy leaves protection. To reach another protected configuration in one batch would require removing a route starting at the common vacant destination, and that route cannot move to any of the original vacancies in one endpoint change.

A single attempt therefore exits with probability 6/36. For nine attempts the lottery exits with probability 1−(3/4)⁶ = 3367/4096. Rejection exits with probability 1−(10/16)³ = 3096/4096. If λ is the per-round probability of leaving protection and T the mean time to return conditional on exit, the protected share is 1/(1+λT). The checker independently solves for stationary weights and first return times.

The [earnings comparison](TRANSFER_SELECTION.md) asks which inherited rules spread when advances and attempts cost resources.

## What the checks establish

The [exact checker](../checks/verify_transfer_turnover.py) reuses the proposal counts for each batch size. Source permutations preserve payoffs and edit probabilities, giving 13 network classes and a single protected class. It checks connectivity in both directions and positive self-loops for the fixed pairs. For the full controller it solves for a number a and potential v such that, at each network, current protection (zero or one) plus the expected change in v is at most a under every action. The chosen policy attains equality. Conditional on an event, its action determines the transition independently of event type. Thus each of the two event types can use the same maximiser. Relabelling lifts the inequalities to all 220 networks.

Summing the inequalities bounds the expected protected fraction up to an endpoint term that vanishes with time because v is bounded. [Lean](../lean/mathlib/Unification/Signalling/TransferTurnover.lean) verifies this telescoping algebra for rational sequences, the exit-count arithmetic and the comparison of occupation fractions. The graph-specific certificate uses exact rational Python arithmetic. Run python3 checks/verify_transfer_turnover.py and, under lean/mathlib, lake build Unification.Signalling.TransferTurnover.

**Thesis.** A common shortage can carry enough information to govern the scale of a response. The model prescribes the menu and compares policies. It leaves open how a population would acquire the response or what it would cost to sense the whole network.
