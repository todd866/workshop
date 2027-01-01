# Can a shared loss select a protective network?

In the [four-source model](TRANSFER_NETWORK.md), four of the 220 ways to connect nine distinct readers can cover every round. Randomly changing a single endpoint after a draw on shared reserves can find these four networks without evaluating alternatives. Responding to the selected reader's own loss leaves all 220 equally represented in the long run when funding continues.

## One bit from the balance

Choose two of the four sources to be positive independently and uniformly each round. Settle the nine transactions. A withdrawal means the combined return after fees is negative, measured before any capacity clipping. On a withdrawal choose a reader uniformly, pick one of its two endpoints and redraw that endpoint uniformly from the two alternatives that change it and keep the endpoints distinct. Reject duplicate connections. The fee covers the attempt. There is no score for a proposed connection and no comparison with the old one.

This is a model of turnover triggered by a shortfall. The trigger is an assumption. It receives no source identities or description of a protective network. The choice of a single movable endpoint follows the [contact model](ECHO_REWIRE.md).

## Finding the four

Each network admits 36 proposals. Each successful move has a reverse proposal. The [enumeration](../checks/verify_transfer_rewire.py) finds one connected graph. Distances to the nearest protected network are zero through four, with counts 4, 24, 120, 68 and 4 respectively. Every unprotected network has a negative return on at least one of the six assignments. With uninterrupted funding there is therefore at least a (1/216)⁴ chance of reaching protection within the next four rounds from any start. Iterating the failure bound gives eventual acquisition with probability one. Once protected there are no withdrawals.

The [maintenance queue](TRANSFER_MAINTENANCE.md) derives the proposal trigger from competition for renewal credits.

## How often does the pool last?

Reserve 225 credits to start each round, the conservative prefunding rule of 25 per reader. Stop if the settled balance falls below 225, even if the next particular assignment would have been affordable. Start at capacity, uniformly among the 216 unprotected networks. With perfect withdrawal detection, count paths for 512 rounds.

| Capacity above 225 | Reached protection | Still searching | Stopped |
|---:|---:|---:|---:|
| 21 | 2.31% | <0.001% | 97.69% |
| 84 | 24.83% | 20.13% | 55.05% |
| 225 | 37.86% | 61.86% | 0.28% |

Percentages are rounded separately. The worst round loses 21 credits, so 84 extra credits suffice to make a successful path possible from every state. Continuing to search after 512 rounds is a separate outcome from failure. The checker counts 216 equally likely assignment and proposal pairs each round, grouping by source relabelling after verifying identical transition counts in each class. It keeps integer path counts, including all unused proposals on rounds without a withdrawal.

## When turnover continues

For the following stationary calculation allow continued operation regardless of balance. Flip the withdrawal bit independently with probability e between zero and one half. If a network loses in l of six assignments, its probability of attempting a move is

    q(l) = e + (1−2e)l/6.

For positive e the stationary weight of a network is proportional to 1/q(l). Indeed, multiplying that weight by the move probability cancels q, leaving the same proposal count in either direction. Connectedness and a positive holding probability give convergence. The counts for l = 0, 1, 2, 3 are 4, 24, 120, 72. Protected networks hold a majority exactly when

    157e + 572e² + 144e³ < 1.

The crossover lies between 0.6227% and 0.6228% bit errors. At 0.1% error the protected share is 86.08%. At 1% it is 38.50%. The change is continuous. For the private control choose the candidate reader first and use its own loss as the trigger. Every reader loses in exactly three assignments, so even after symmetric bit errors each proposal has the same trigger probability of one half. The stationary protected share is 4/220, about 1.82%.

With finite capacity any positive bit error eventually defeats permanent protection under these assumptions. There is a positive chance to follow a finite path to an exposed state and then to stay there through enough repeated losses to stop. The finite graph gives a uniform positive lower bound on this chance over a sufficiently long block. This distinction prevents interpreting the stationary percentages as survival probabilities.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferRewire.lean) verifies the trigger counts, cancellation in detailed balance, cleared polynomial, integer monotonicity, numerical bracket and one-step reserve inequality. Graph coverage, rates and finite path counts are checked by enumeration. The Markov chain arguments are on paper. Run python3 checks/verify_transfer_rewire.py and, under lean/mathlib, lake build Unification.Signalling.TransferRewire.

**Thesis.** A shared consequence can select relationships invisible to the earnings of any one reader. The model assumes common accounting, spare capacity, the shortfall trigger and a fixed number of readers. It leaves open how an exchange creates that trigger or how it survives competition with readers that avoid its costs.
