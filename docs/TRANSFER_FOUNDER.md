# Can a single assembled founder establish a lineage?

Under a two-offspring model with a changing common environment, the chance of surviving indefinitely is positive when the three parts are transmitted together. It is zero under independent losses at the same individual retention rate. Yet after twelve generations the two survival probabilities are close.

## From relative success to actual offspring

The [assembly comparison](TRANSFER_ASSEMBLY.md) measures relative growth. Here we add a demographic assumption. Set the independently resetting reference at replacement, one expected offspring per parent. Allow two independent offspring opportunities per parent. Each succeeds with probability half the class mean, where the favoured and unfavoured means are respectively

    (8/7) H/C    and    (6/7) H/C.

Here C = 1+0.012 × 0.729 and H is 0.999 for joint transmission or 0.999³ for independent transmission. Loss of any required part makes that opportunity fail. Conditional on success, the child keeps the parental parity with probability 1729/2000 and changes it otherwise. This is the parity law of three independent switch errors at 5%. With probability 1/4 the environment then exchanges the favoured and unfavoured labels for everyone. These environmental flips are independent across generations.

Start with one founder drawn equally from the two classes. There is no immigration or ceiling on total population. Conditional on the whole environmental history, different parents reproduce independently. We use expected funding in the slot probabilities. We do not draw a single parental funding outcome that could disable both slots together.

## A survival test along one history

Fix the environmental history. Let Sₜ be the expected number of descendants in generation t given this history, and Pₙ the chance of at least one descendant at n. Define Bₙ as the sum of 1/Sₜ from t = 0 through n−1. Then

    1/Sₙ + Bₙ/4 ≤ 1/Pₙ ≤ 1/Sₙ + 9Bₙ/2.

Consequently the founder has positive probability of surviving forever exactly when the series of reciprocal expected counts converges. Small expected populations at intermediate times matter even if the final expectation is large.

To derive the bounds, propagate expected counts a,b forward to t and survival probabilities u,v backward from n to t+1. Order u,v to account for the common flip. For each parental class multiply its offspring mean by its child's expected survival probability to get x or y. Two independent slots give survival g(x) = 1−(1−x/2)². Write U = a g(x)+b g(y) and V = ax+by. These are consecutive values of the expected number of individuals with surviving descendants at n.

The mixing probabilities give x ≤ 9y and y ≤ 9x. With S = a+b,

    V² ≤ 4S(V−U) = S(ax²+by²) ≤ 9V²,    V/2 ≤ U ≤ V.

Thus 1/U−1/V lies between 1/(4S) and 9/(2S). Sum from the initial value Pₙ to the terminal value Sₙ and use continuity of probability for decreasing survival events.

## What changes with joint transmission?

Conditional expected counts follow the previous two-class growth calculation because we placed the reference at replacement. With joint transmission the [positive log growth bound](TRANSFER_FIDELITY.md) makes the reciprocal series finite almost surely. Independent losses give negative log growth by the [mean contrast bound](TRANSFER_ASSEMBLY.md), hence extinction almost surely.

| Transmission | Chance of descendants after 12 generations | Chance of indefinite survival |
|---|---:|---|
| Together | 21.612% | Positive, magnitude unresolved |
| Independently | 21.322% | Zero |

These are conditional on starting with a complete founder. Even in the favourable case more than 78% die out by generation twelve. A different absolute recruitment scale can shift both outcomes. A fixed finite population with a uniform chance of losing every remaining member in a round eventually goes extinct.

The [shared funding model](TRANSFER_SIBLINGS.md) gives siblings one parental decision and varies the number of independent sources.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferFounder.lean) checks the survival polynomial identities, row comparison, bounds and telescoping step. [Exact checks](../checks/verify_transfer_founder.py) compare the bounds with outward-rounded backward probabilities on all 4,096 twelve-transition histories for each mode. The two averaged intervals have widths below 10⁻¹⁵. Run python3 checks/verify_transfer_founder.py and, from lean/mathlib, lake build Unification.Signalling.TransferFounder. The stochastic construction and infinite-time inference are on paper.

**Thesis.** Shared transmission can change whether one assembled group has any chance of founding a lasting lineage. Short observations may give little indication of the difference.
