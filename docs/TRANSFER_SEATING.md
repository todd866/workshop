# Can deliberate placement rescue a rare convention?

For the rule that declines the fourth clockwise exchange on readings 2 or 3, every placement of every nonempty set of carriers loses on average against unaffected groups. This holds for the two orders below with 62% pooling, price 5000, shared interruptions and a 10% chance of reading the true stock. Seats are chosen before stocks are randomly placed. All other members share.

## A bound for every placement

A skipped transfer changes both endpoints in round four. Each endpoint's change can reach itself and two more members in round five. A fixed seat therefore receives changes from at most six initiating positions, including itself. For a carrier at that seat, enumerate the subsets of the other five potential sources to bound its private gain by P. This bound allows different seats to use different maximising configurations.

To bound group gain, write S for the sum of changes to all members' returns from one initiator. Let B(j) be the additional total effect of combining it with a second initiator at offset j, after subtracting both single effects. Squared imbalance produces only single and pair terms because decisions are simultaneous and the final transfer is linear. The group gain per initiator is at most

    G = S + (1/2) ∑_{j=1}^{21} max(0,B(j)).

This counts each possible favourable pair twice before halving. With k founders the mean pooled gain among founders is bounded by 0.38 P + 0.62 k G/22. In this case G is negative, so replacing k by one gives a uniform upper bound.

| Order | Upper bound on founder gain, rounded up |
|---|---:|
| 1, 3, 7, 5, 9 | −83.80 |
| 1, 3, 7, 9, 5 | −81.62 |

The check computes single effects by changing one path row at a time with the [conditional second moment](TRANSFER_SELF_STOCK.md). It computes cross terms from the [two-trigger moments](TRANSFER_FREQUENCY.md), mixing the true-reading and independent-replacement cases after computing each. The bound is sufficient. It is inconclusive for some other cues.

## Correction to earlier comparisons

The earlier population welfare and [founder calculations](TRANSFER_FOUNDERS.md) used the change to the group mean from one initiator as the coefficient for a whole population. Multiplying both group coefficients by 22 corrects that error. Private incentives and within-environment payoff differences already used the per-initiator units correctly. The earlier local sign reversal at twenty founders is withdrawn. Both schedules give a local advantage and a global loss. This differs from the [43% comparison](TRANSFER_FREQUENCY.md), which compares types facing the same independently sampled neighbours.

[Lean](../lean/mathlib/Unification/Signalling/TransferSeating.lean) checks the list expansion, pooling algebra and negative-bound step. [Exact arithmetic](../checks/verify_transfer_seating.py) checks local configurations, all two-founder distances and the full ring. For four cue settings in each order the one-founder score, uniform two-founder average and full-ring mean match the corrected formula. The spatial bound is derived here on paper.

    python3 checks/verify_transfer_seating.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferSeating

**Thesis.** A spatial arrangement alone cannot establish this particular rule under these assumptions. Placement correlated with stocks or a change in how groups reproduce would be different models.
