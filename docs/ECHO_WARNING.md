# How much of a reference must survive to warn of a change?

In the [five-phase exchange model](ECHO_COLLISION.md), a receiver can generate a warning without reading the control that exchanges its memory with a bath. Store a tag before contact and compare it with the same tag function applied afterwards. Only a difference triggers a restart. At 10% exchange probability, three tag values suffice to retain the advantage across all 37 starting mixtures against the 40-read competitor. Two fall just short.

## The protected part of the receiver

Assign the five labels to groups. Before each contact independently permute the labels uniformly and retain that assignment through the comparison. Keep the old group index safe for one contact. The tag, permutation and confirmation status are assumed protected. The tag distinguishes groups without storing the full phase unless all five groups are singletons. A binary tag can be turned into the warning by XOR with the new tag. Given the new tag, this operation is reversible.

With group sizes nᵢ, the fraction of distinct ordered pairs separated is

    d = 1 − Σ nᵢ(nᵢ−1)/20.

Uniform relabelling makes this the detection probability for every particular change. A two-group cut separates at most 12 of the 20 pairs. An exchange with a uniform bath changes the phase with probability 4/5, so a contact with swap probability f raises an alarm with probability 4fd/5. Unchanged phases never raise a tag alarm. A fixed partition could leave specific changes permanently invisible.

## All seven partitions up to relabelling

Use the [nine-interval rule](ECHO_UPKEEP.md). The receiver spends 38 population reads and is compared with the controller allowed 40 on average. Success means keeping the initial lead through all 36 updates. The cutoff is the first swap probability where a strict advantage fails in any mixture. Each time the limiting start is twelve identical labels.

| Group sizes | Detection given change | Swap cutoff | Ideal warning reset at f = 10%, in kBT |
|---|---:|---:|---:|
| 5 | 0% | 5.9292% | 0 |
| 4+1 | 40% | 8.1160% | 1.133 |
| 3+2 | 60% | 9.8986% | 1.541 |
| 3+1+1 | 70% | 11.0900% | 1.727 |
| 2+2+1 | 80% | 12.5690% | 1.903 |
| 2+1+1+1 | 90% | 14.4329% | 2.070 |
| 1+1+1+1+1 | 100% | 16.8110% | 2.230 |
| Direct swap control | 100% | 13.4488% | 2.601 |

The direct control also reports swaps that preserve the label. Mandatory restart discards progress on those events. With a full protected phase, the receiver could instead restore the old phase. That alternative is outside this comparison. The three-value minimum applies only to the independently permuted equality checks above.

## The reset convention

Suppose a monitor writes eight warnings even if the vote is already spent. It resets each symmetric binary register without side information using a thermal reservoir at temperature T. For alarm probability p, the [Landauer entropy bound](https://arxiv.org/abs/1306.4352) gives the ideal lower bound on mean heat to the bath in units of kBT as

    8 [−p ln p − (1−p) ln(1−p)].

For direct control p = f. The table excludes phase storage, tag preparation and reset, selection of permutations and control of the response. Reusing side information or stopping monitoring early changes this ledger. The thermal and read columns have no calibrated conversion. Passing the read comparison alone cannot establish an energetic advantage.

## Verification and biological thesis

[Lean](../lean/mathlib/Unification/Signalling/EchoWarning.lean) checks binary comparison, its inverse, the cut bound and the mixture identity. The [exact calculation](../checks/verify_echo_warning.py) enumerates permutations and uses the [contact recursion](../checks/verify_echo_collision.py). On exchange, mix silent replacement with probability 1−d and exact change detection with probability d. This reproduces the effect of each independent tag comparison. Cutoffs use exact rational brackets, while the entropy column uses numerical logarithms.

Run `python3 -B checks/verify_echo_warning.py` and, from lean/mathlib, `lake build Unification.Signalling.EchoWarning`.

A biological reader might protect a smaller record just long enough to detect damage. Comparing a change-sensitive response with a disturbance-sensitive one would test whether unnecessary restarts matter. The model supplies the protected channel and does not identify its molecular implementation.
