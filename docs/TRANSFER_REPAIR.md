# Does paying for repair first amplify selection?

In the [timing inheritance model](TRANSFER_SPREAD.md), the takeover probability rose from 0.87% to 4.35% when only surplus funded reproduction. A fixed repair bill can produce that result, but its size matters. Varying the bill by one unit either way drops the probability to 0.90% even at the same mean.

## Follow the unpaid bill

Keep 115 families, a redraw cost of one and the same two-round expected recruitment scores. Interpret those scores as credits convertible into maintenance or replacement at a common rate. A family owes repair before it can fund a new copy. Its mean bill is set to 860.16, the score of the free action across two rounds. This calibration reproduces the previous surplus comparison. The model does not derive that value.

Let x be income after the mean bill. A deviation z in net resources gives a replacement weight max(0,x+z) and leaves max(0,−x−z) unpaid. Their difference is x+z. Use expected weights before sampling a parent. The model assumes a separate reserve covers shortages without changing later scores. It tracks that liability but leaves reserve exhaustion open. This is a change in the repair bill alone. Income still uses expected encounter scores.

For carrier and resident mean balances a ≥ b > 0 and a common distribution of deviations with zero mean, write W(x) for expected replacement weight. Then

    0 ≤ W(a)−W(b) ≤ a−b,       W(b) ≥ b,
    1 ≤ W(a)/W(b) ≤ a/b.

Taking the positive part cannot increase a difference. The unpaid bill explains the second inequality. Thus at every mixed count, stochastic repair can only weaken the carrier's relative advantage compared with subtracting the same fixed bill. In the [fixation formula](TRANSFER_SPREAD.md) this increases each resident-to-carrier ratio or leaves it unchanged. Takeover cannot become more likely. This argument requires the same deviation law for both types at each count.

## What changes when repair has many parts?

Split the bill into m equal components. Each independently costs (860.16 ± 1)/m with equal probabilities. The variance of the whole bill is 1/m. Exact binomial averages give the following one-carrier takeover probabilities.

| Components | Takeover |
|---:|---:|
| 1 | 0.90472% |
| 2 | 0.97423% |
| 3 | 0.93962% |
| 16 | 1.07915% |
| 256 | 1.65888% |
| 1,024 | 2.39385% |
| Constant bill | 4.34529% |

The fixed-bill limit follows from E|z| ≤ 1/√m and the unit slope bound on the positive part. The approach is uneven. For 0 ≤ x ≤ 1/3, two components give W(x) = (1+3x)/4 while three give (2+4x)/8. Two shocks cancel exactly half the time. Three cannot cancel exactly. In this range the third component reduces the carrier-to-resident ratio whenever a > b. The sweep from 1 to 80 components found 39 decreases. This discrete effect need not survive a continuous distribution of costs.

Even without fluctuations, lowering the fixed bill from 860.16 to 860.15 reduces takeover to 2.79356%. Lowering it to 859.16 gives 0.90472%. The original large effect depends on leaving very little income after repair.

The [mutual repair model](TRANSFER_MUTUAL.md) removes the external reserve and derives the required joint constraint.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferRepair.lean) checks the balance, contraction, finite common-law ratio bound and the two-to-three reversal. The limiting argument and application to the fixation formula are on paper. The [exact check](../checks/verify_transfer_repair.py) sums binomial weights using integer arithmetic and reuses the previous replacement recurrence.

    python3 -B checks/verify_transfer_spread.py
    python3 -B checks/verify_transfer_repair.py
    cd lean/mathlib
    lake env lean Unification/Signalling/TransferRepair.lean

**Thesis.** The stability of maintenance costs can affect how strongly a useful distinction is inherited. The physical question is whether the system can keep a small surplus available for copying while also covering the shortfalls that a variable bill creates.
