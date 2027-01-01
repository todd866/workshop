# Can a population pay every repair bill without a reserve?

With 115 families, fair independent repair shocks leave a pooled shortfall in 42.61% of episodes. A different joint law pays every bill while preserving every individual and pair distribution. Flipping one randomly chosen sign in that law raises the shortfall probability to 49.14%, again preserving every pair distribution.

## What must the pool cover?

Keep the [repair calculation](TRANSFER_REPAIR.md) at unit redraw cost and mean bill 860.16. Use expected income from the two contact rounds, then charge actual repair bills. Each family's deviation Xᵢ is +1 for a cheaper bill or −1 for a dearer bill. Each is fair and every pair is independent. Write S for their sum.

Families settle together. Family i contributes Xᵢ−S/115, receiving a transfer if that amount is negative. Transfers sum to zero. Each keeps its own mean balance plus S/115. This assumes enforceable pooling with no transfer costs or interim liquidity constraint. There is no external reserve.

At every carrier count the population's combined mean balance T is strictly between 1 and 3. Each family's mean balance exceeds 1/115. Since S is odd, S ≥ −1 leaves everyone positive and S ≤ −3 leaves too little for any allocation to pay all bills. The [exact check](../checks/verify_transfer_mutual.py) verifies these thresholds using the earlier occupancy calculation.

## Derive the necessary pattern

Fairness and pair independence give E[S] = 0 and E[S²] = 115. Hence

    E[(S+1)(115−S)] = 0.

If the pool always pays, both factors are nonnegative. Their product must vanish on every outcome with positive probability. This forces the total to be −1 or 115. Its mean then fixes the probabilities. A symmetric way to realise the required totals is

| Probability | Families with cheaper bills | S |
|---:|---:|---:|
| 115/116 | Choose 57 uniformly | −1 |
| 1/116 | All 115 | 115 |

Any given family has probability 1/2 of a cheaper bill. Any given pair has probability 1/4 of both having cheaper bills. The forced totals determine the distribution of counts, leaving the identities within a count open unless symmetry is imposed.

There is a measurable price for this guarantee. The totals force E[S³] = 115 × 114. Expanding the cube, terms with repeated indices average to zero. The average of E[XᵢXⱼXₖ] over distinct triples must therefore be **1/113**. Triple independence rules out guaranteed payment. Conversely, keep the fair pairwise independent assumptions but allow failures. Then

    E[(S+1)²(115−S)] = 115 × 114 − E[S³] ≥ 0.

So 1/113 is the largest possible average triple product. Equality forces exactly the two solvent totals because every term on the left is nonnegative. This gives an equivalence under the stated assumptions. Each shortfall contributes at least 472 to the integrand since S ≤ −3, so dividing the third-moment deficit by 472 also bounds the probability of failure from above.

## What breaks the guarantee?

Independent signs give a shortfall when at most 56 families have cheap bills. In the coordinated law, flip exactly one uniformly chosen sign independently of the original draw. A shortfall now occurs when a cheap bill flips in the 57-cheap state, with probability 57/116. Each fixed choice of flipped index preserves every uniform pair law. This is a single error in every episode. If the error occurs only with probability ε, the failure probability is ε × 57/116.

## When is a parent chosen?

Under the solvent law each family's expected remainder equals its mean balance. Selecting a parent proportionally to those expectations restores the [surplus model](TRANSFER_SPREAD.md) takeover probability of **4.34529%** from one carrier.

Alternatively draw fresh shocks each episode, settle bills and then choose a parent proportionally to the realised remainders. For a family with balance x before shocks, its conditional chance is (x+S/115)/(T+S). Clearing the common denominators after averaging gives a weight proportional to

    W(x) = 115(115x−1)(T+115) + (115x+115)(T−1).

For carrier and resident balances a > b, bW(a)−aW(b) = 115 × 116 × (a−b) > 0. Selection is stronger in this order of events. The exact takeover probability rises to **9.43634%**. This assumes one replacement even when little surplus remains. No takeover probability is assigned to the insolvent controls.

The [selection model](TRANSFER_EXCHANGE.md) reduces shortfalls while preserving every pair law.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferMutual.lean) checks the finite moment argument, endpoint restriction, third moment, pair probabilities, coverage and weight identity. The transfer interpretation and expansion into distinct triples are on paper. Exact arithmetic checks all carrier counts and shock totals, then both replacement conventions.

    python3 -B checks/verify_transfer_mutual.py
    cd lean/mathlib
    lake env lean Unification/Signalling/TransferMutual.lean

**Thesis.** A collective relationship can make repair possible even when no pair of participants reveals it. This calculation derives a necessary constraint on that relationship. It leaves open how a population could generate or protect the required coordination.
