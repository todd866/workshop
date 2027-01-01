# When can a finite supply pay for a shared decision?

Ten readers compete for the same parcels. One shared decision can benefit all ten because it changes how many of those parcels are useful. At high supply even a poor decision can feed everyone. More supply then weakens the incentive to improve the decision.

## What a better choice buys

Keep the [shared environmental path and partner task](READER_OVERLAP.md). Each member can use at most one parcel per encounter. Allocate B parcels before the outcome, independently of reader type. Each parcel goes to just one recipient. A correct choice makes every parcel useful. After a wrong choice each parcel independently works with probability q. At most min(B,10) members can benefit in any realisation.

For random independent recipients the chance a given member gets nothing useful is X = (1−1/10)^B after success and Y = (1−q/10)^B after failure. If a change improves the chance of choosing correctly by G, the member gains G(Y−X) expected captures before charges. The same contrast multiplies the incentive of every member. The model supplies a common choice and its effect on usability. It assigns no extra reward for membership.

Keep the numerical prices from the previous comparison, now expressed in units of one useful capture. The adopter spends 8 × 10⁻¹² per encounter and pays 10⁻¹⁰ per positive report. These illustrative costs leave the number of deliveries unchanged. There is no calibration to joules.

| Wrong-choice usability q | Delivery | Parcels where the first change pays | Parcels where all ten changes pay |
| ---: | --- | ---: | ---: |
| 5% | Random | 12–87 | 20–48 |
| 5% | Balanced | 7–85 | 9–48 |
| 5% | Concentrated surplus | 7 or more | 9 or more |
| 20% | Random | None | None |
| 20% | Balanced | 9–19 | 10–11 |
| 20% | Concentrated surplus | 9 or more | 10–11 |

These rows assume private observations along the common path. Copy observations and clears in one encounter in ten at q = 5% and at most two changes pay under random delivery, at most nine under either alternative. Candidates keep the original rule. The calculation compares successive marginal incentives. It does not derive group formation, fixation or a supply-dependent loss of an established rule.

## Why the upper threshold can disappear

With random delivery write x = 1−1/10 and y = 1−q/10. The increase in contrast from one extra parcel is Δ = (yY−xX)−(Y−X). At the next step it is xΔ − (y−x)(1−y)Y. For 0 < q < 1, once the increase becomes nonpositive every later increase is negative. Both miss probabilities tend to zero. If q = 0, every extra parcel still improves the contrast.

Balanced delivery cycles through random permutations of the members. Concentrated delivery first covers distinct members, then sends every extra parcel to a single uniformly chosen member. This randomisation makes the comparison symmetric before allocation.

There is an exact conflict between two objectives. A member receiving k ≥ 1 parcels contributes (1−q)^k to the difference between the two outcomes. A member receiving none contributes zero. For 0 < q < 1, moving a spare parcel to an uncovered member strictly increases total contrast. Once all are covered, write r = 1−q. Two members with extras whose respective all-fail probabilities are U and V contribute rU + rV. Moving all extras to one raises this by r(1−U)(1−V). Repeating these moves maximises total contrast at the concentrated allocation.

After everyone is covered, correct choices already feed all ten. Concentration therefore preserves the value of information by reducing the number fed after a mistake. Selecting for the strongest incentive to learn can conflict with maximising expected captures. The allocation rules here are comparisons. No population is assumed to evolve towards concentration.

## Verification

[Lean](../lean/mathlib/Unification/Signalling/ReaderSupply.lean) links the previous gain formula to capture, proves the sign propagation and zero-leak control, and checks both allocation exchanges. The global allocation argument above iterates those exchanges on paper. The [replay](../checks/verify_reader_supply.py) checks 27 settings at every integer supply from 0 through 200 with rational bounds. Beyond 200 the random contrast keeps falling and balanced delivery can only improve the wrong outcome. For concentrated surplus the replay checks the limiting lower bound 9(1−q)/10 for every surviving change.

    (cd lean/mathlib && lake build Unification.Signalling.ReaderSupply)
    python3 -B checks/verify_reader_supply.py
