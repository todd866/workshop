# Can resource sharing select a communication channel?

Suppose that unequal stocks reduce group yield and exchange takes time. On the 22-member ring of the [distributed reader](TRANSFER_DIFFUSION.md), minimising these two costs selects exactly the contacts that let every member distinguish low from high group intake. The score never tests a decision. The group still needs a response threshold to use the information.

## What selection compares

Each round every member keeps a third of its stock and sends a third to each partner at a common distance k in opposite directions. Allow distances 1 through 10, repetitions and any number n of rounds. The updates commute because they are cyclic convolutions. Selection can therefore distinguish multisets of distances, leaving their order free.

Compare groups on the same nonconstant stock multiset placed uniformly at random, independently of the schedule. Charge the expected fraction R of the initial sum of squared deviations from the mean remaining after exchange, plus a price per round. For example, under a quadratic concave yield function the linear terms cancel at fixed total stock and the squared deviations measure forgone yield. This is a group objective with equal prices for all distances. It excludes installation costs.

## Price interval

Write t = 3ⁿ and wᵢ for the integer path counts to one member, summing to t. Put m = ∑wᵢ². If each initial stock has variance v, every distinct pair has covariance −v/21 since the sum is fixed and positions are exchangeable. Expanding the variance of the weighted average gives

    R = (22m − t²)/(21t²).

For q = floor(t/22), summing (wᵢ − q)(wᵢ − q − 1) ≥ 0 proves that counts differing by at most one minimise m. Scale the loss by H = 21 × 9⁶ and write P for the scaled price. The score is HR + nP.

| Rounds | Minimum HR | Multisets attaining it |
|---|---:|---:|
| 0 | 11160261 | 1 |
| 1 | 3365793 | 10 |
| 2 | 767637 | 30 |
| 3 | 61965 | 10 |
| 4 | 8505 | 20 |
| 5 | 189 | 1 |
| 6 | 57 | 10 |

For **132 < P < 8316**, five rounds win. Six tie at the lower endpoint and four at the upper. Seven or more rounds already cost too much even with zero residual. The unique five-round optimum uses **1, 3, 5, 7, 9** once each. Every member receives 11 paths from each source and one extra from the opposite source. The earlier threshold guarantee then holds for every placement, even though the objective averages over placements. The price unit here is a fraction of initial dispersion. Converting it to the earlier resource budget requires a yield coefficient.

## Can a population find it?

Assume schedules can be inherited and compared by their expected group score. Starting empty, compare the incumbent with every insertion, deletion or replacement of one distance. Choose any best variant and stop if the incumbent is best. For **1800 ≤ P ≤ 7500** all paths reach the optimum in at most eight edits. The exact search visits 157 multisets. It intersects linear price inequalities for each candidate and allows all ties, even allowing the price to vary within the interval at each edit. At fixed length five, every other one of the 2,002 multisets admits a replacement lowering m without increasing any partial sum of the largest counts.

Two controls delimit the finding.

* If earlier contacts cannot be revised, greedily adding the best next distance gives 330 ordered paths through five rounds. Only 60 attain the optimum. On 130 paths a reachable low-intake placement matches or exceeds a high-intake reading, defeating an increasing threshold. Path counts carry no probability weights.
* With alternating high and low stocks, every odd distance multiplies the deviation by −1/3. Five repetitions of distance one tie the selected schedule on this input. Structured placement can remove the incentive for varied contacts.

The [individual participation test](TRANSFER_RECIPROCITY.md) adds reciprocal refusal and costs of intermediate imbalance.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferGradient.lean) checks the existing kernel, covariance algebra, integer inequality and price comparisons given the table bounds. The covariance argument and summation are on paper. [Exact enumeration](../checks/verify_transfer_gradient.py) checks the table, uniqueness, edit paths and controls. Run from the repository root with Python 3 and from lean/mathlib with the project toolchain.

    python3 checks/verify_transfer_gradient.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferGradient

**Thesis.** A channel can arise as a consequence of moving a resource that members already need. The model supplies synchrony, a ring, group comparison and the available edits. It leaves open how a response evolves, whether individual incentives support sharing, and whether early life followed this route.
