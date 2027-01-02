# Can shared interruptions stabilise a rule that independent mistakes cannot?

At the same individual reading accuracy, coordination of errors can change which rules resist invasion. Under order 1, 3, 7, 9, 5, refusing the fourth clockwise contact on observed stocks 2 or 3 is never a strict equilibrium under independent redraws. It becomes one when interruptions are shared and the probability of using the true stock lies between approximately 0.082328 and 0.149802.

Keep 62% pooling, price 5000, interim weight 1/45 and random grouping. Compare all 32 trigger sets. The members commit before the contacts and cannot observe whether the cue is a redraw. At an interruption each member samples a fresh value independently. The timing of interruption can be common even when the replacement values differ.

## Two channels with the same individual performance

Keep the symmetric matrix M, intercept h, focal marginal π and binary trigger rules of [the noiseless repertoire](TRANSFER_REPERTOIRE.md), now under independent stock misreading. Each member observes its true stock with probability q in [0,1], else redraws independently from π.

## Channel adjoint and quadratic scores

The channel is K = qI + (1−q)1π^T. A pure observed-cue rule s in {0,1}^5 induces true-stock refusal vector

    u = Ks = qs + (1−q)1(π·s).

Relative to full sharing, by independence, resident s generates true-stock marginal gain w = h+Mu. A mutant with rule r induces v = Kr and relative pooled score (Kr)·w = r·(K^T w), giving observed-level score

    B_j(s,q) = (K^T w)_j = q(h+Mu)_j + (1−q)π_j ∑_i (h+Mu)_i.

Resident s is a strict equilibrium when B_j(s,q) is positive on s_j=1 and negative on s_j=0.

Writing s̄=π·s, u(q) = s̄1 + q(s−s̄1) and w(q) = h+Mu(q) are affine in q, so B_j(s,q) is a quadratic a_2 q^2 + a_1 q + a_0 for every pure resident and level.

## What changes when interruption is shared?

If the whole group either reads correctly or redraws, condition first on that common event. The expected score is the straight line between B(s,0) and B(s,1). With independent interruptions it follows the quadratic above. The gap comes from the product of the focal response and its partners' responses. The distribution of a single member's true and observed stocks is identical in the two models.

Select the common protocol with probability ρ each generation and the independent protocol otherwise. For 0 < q < 1, ρ equals the pairwise correlation of the indicators for using the true stock. At q = 0.1 the 2-or-3 rule becomes strict above ρ ≈ 0.862908. The limiting distinction is whether to share on reading 6. At q = 0.1 the chance of an accurate reading exceeds 10% because a redraw can match.

A second result qualifies the [frequency reversal](TRANSFER_FREQUENCY.md). At 43% six-only readers and 57% unconditional sharers, order 1, 3, 7, 5, 9 favours sharing at every q. The other order favours the six-only rule only above q ≈ 0.990051 with independent interruptions or q ≈ 0.989268 with shared ones. Below those boundaries sharing is the unique best response. At the boundary the two responses tie. The earlier reversal is sensitive to about one percent redraws.

## Exact Bernstein isolation

On a rational interval [l,r] ⊆ [0,1], setting q = (1−t)l + tr writes a quadratic P as b_0(1−t)^2 + 2b_1 t(1−t) + b_2 t^2, with rational Bernstein coefficients b_0=P(l), b_2=P(r) and b_1=a_2 lr+a_1(l+r)/2+a_0. Because the basis weights are nonnegative and never vanish together, b_0,b_2>0 with b_1≥0 certifies P>0 on [l,r] (reversed signs certify P<0). Conflicting signs trigger exact rational midpoint subdivision. For these data the check requires each remaining boundary interval of width at most 2⁻²² to have one strictly monotone crossing and strict margins on every other coordinate. It would fail on an unresolved tangency.

## Extremes and mutation

At q=1, K=I and B_j(s,1) = (h+Ms)_j, recovering the noiseless repertoire. At q=0, u=s̄1 and B_j(s,0) = π_j(1·h + s̄1^T M1). Since every π_j>0, all coordinates share one sign, ruling out strict selective equilibria with a tie allowing any rule.

Here misreading changes behaviour within a generation. The inherited response rule stays fixed. A mutation model would have to specify transitions between rules across generations.

[Lean](../lean/mathlib/Unification/Signalling/TransferMisreading.lean) proves the channel adjoint, quadratic reduction and integer Bernstein sign certificates. The [exact check](../checks/verify_transfer_misreading.py) supplies the rational intervals and the comparison of both schedules. The common interruption argument and its correlation interpretation are on paper.

    python3 checks/verify_transfer_misreading.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferMisreading

**Thesis.** A population may support a convention because its members lose access to evidence together. This model assumes the interruption process and tests resistance to rare alternatives. It does not establish how the population reaches that convention.

The [founder comparison](TRANSFER_FOUNDERS.md) tests whether a rule can spread when rare.
