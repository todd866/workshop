# Which single bit should a receiver keep?

A receiver that gets one chance should record whether the number of failed deliveries is odd. A receiver that repeats the same question until it can distinguish the two environments with 75% average accuracy should record whether **all four deliveries failed**. That question is also cheaper to evaluate when reads can stop early.

Use the two equally likely [four-slot laws](ROUTE_DIVERSITY.md) throughout. Transfers are independent conditional on the law. A reader chooses a yes-or-no function of the four potential failures before each transfer. It retains that answer alone from the transfer. The final decision can use every retained answer. Time spent reading, receipts and intermediate outcomes are unavailable to the decision.

## One observation or many?

The perturbation adds 0.0000002 to each even word and subtracts it from each odd word. The largest single-trial probability difference therefore comes from collecting all eight words of one parity. This gives eight times the difference of the all-failed question. Even so, the best single-trial accuracy is only 50.00008%.

For repeated use of one fixed question the first sample size reaching 75% is **3,699,136 transfers**. Only the all-failed question and its complement reach the target at that horizon. For this question the [adjacent sample certificate](ROUTE_DIVERSITY.md#how-much-observation-would-distinguish-the-two-laws) already proves the cutoff. The [new replay](../checks/verify_one_bit_transfer.py) excludes every rival, checking all 32,768 binary partitions up to swapping the answer labels. A shorter record cannot help since extra answers can be ignored.

With sequential access in the stated route order, the all-failed question stops at the first success. Its mean number of slots inspected lies between 1.010101 and 1.010102 under both laws. Exact parity needs all four since either value of an unread bit remains possible. This counts inspections only. It assumes access to potential outcomes and assigns no energy price to reading, storing or clearing the answers.

## Can changing questions avoid the rare event?

At the same horizon any reader reaching 75% must ask the all-failed question or its complement **more than 1,427,232 times in expectation** under the equal-prior mixture. This allows choices based on earlier answers and independent randomisation. It leaves open whether changing questions can shorten the experiment.

For distributions P and Q on histories, define affinity as the sum of √(P Q) over histories. It starts at one. Each question with yes probabilities p and q has affinity loss

    d = 1 − √(pq) − √((1−p)(1−q)).

At a history the contribution to total affinity loss is d times the square root of the product of the two history probabilities. That weight is at most their arithmetic mean. Sum over the decision tree. Independent random seeds can be included in the starting history with identical probabilities under both laws.

Let A bound the rare question's loss and B bound every other loss. The replay rounds each square root down using integer square roots with a common denominator. For n questions and expected rare count R, total affinity loss is at most nB + (A−B)R. Stopping early can be represented by constant questions.

Grouping histories by the final binary decision can only increase affinity by Cauchy–Schwarz. If the decision probabilities differ by x, the resulting affinity squared is at most 1−x². Thus with no rare questions, x² ≤ 2nB < 0.388² and accuracy stays below 69.4%. To reach 75% requires x ≥ 1/2 after orienting the decision. Total affinity loss must then exceed 0.13397 because √3/2 < 0.86603. Substitution gives the stated bound on R.

[Lean](../lean/mathlib/Unification/Signalling/OneBitTransfer.lean) checks the branching identity, mean-mass bound, summation over time and final binary inequality. The decision-tree and grouping arguments are on paper. The numerical bounds are exact rational comparisons. These are model results about observability. They do not show that a population evolves the winning reader.

    (cd lean/mathlib && lake build Unification.Signalling.OneBitTransfer)
    python3 -B checks/verify_route_diversity.py
    python3 -B checks/verify_one_bit_transfer.py
