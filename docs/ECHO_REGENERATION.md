# Can a defence rebuild its reference after the cue disappears?

A pattern can persist when left alone yet fade after damage. In a five-phase model, a stable positive bias exists above survival 16/21. Recovery after independently blanking half the stored readings needs survival above 10/13. A narrow interval separates maintenance from repair.

## Intervention

Take the [five-phase reader](ECHO_REFERENCE.md). Each reading has probability (1+4b)/5 of the learned phase and (1−b)/5 of each other phase. Three independent readings vote by using the second if it matches the third, otherwise the first. The result survives with probability r and is replaced by a uniform draw otherwise. Each layer therefore maps bias b to

    F(b) = r b (6 + 3b − 4b²)/5.

Disconnect the cue and clear the output. Retain each underlying reading independently with probability s, replacing the rest uniformly. The generic reader survives and never receives the identity of the learned phase. Starting from the upper positive fixed point h, the first available bias is sh. Each successive output uses a fresh level of a tree with independent branches. The result concerns recovery of the distribution of the output. It cannot establish that a finite circuit rebuilds itself.

## Where repair begins

For 16/21 ≤ r ≤ 1, take the larger solution of r(6+3h−4h²)=5, so 3/8 ≤ h ≤ 1. For 0 < s < 1,

    5[F(sh) − sh] = r s h² (1−s) [4(1+s)h − 3].

Eliminating h gives a measurable condition for a first increase,

    r > 20(1+s)² / [24(1+s)² + 9s].

The extra factor in the elimination, 4(1+s)h−3s, is strictly positive since it is at least 3(1−s)/2. The map is increasing on [0,1] because its derivative is 6r(1−b)(1+2b)/5. Iteration therefore cannot cross a fixed point. Above the boundary the bias grows toward h. Below it the bias falls toward zero. At equality the residual bias stays at the lower fixed point. This limit follows by continuity and the quadratic fixed-point equation.

With s = 1/2 the boundary is 10/13. Three levels use 27 readings per output.

| Survival | Before damage | After damage | After three levels |
|---:|---:|---:|---:|
| 250/327 | 0.45 | 0.225 | 0.21782 |
| 10/13 | 0.50 | 0.250 | 0.25000 |
| 125/161 | 0.55 | 0.275 | 0.28607 |

## Same average damage, different recovery

Instead toss one coin for the whole tree. Keep everything with probability s or replace everything with independent uniform readings. Every leaf has the same marginal distribution as before. Conditional on the coin, the bias stays at h or zero at every depth. The average therefore stays at sh even where independent damage allows recovery. Geometry of loss matters even with identical single-site statistics.

With complete replacement, F(0)=0. No amount of further voting favours the original phase. In the opposite limit, as s approaches zero from above, the survival threshold approaches 5/6. Recovery from an arbitrarily small trace and reconstruction from no trace are different claims.

## What changes in a finite population?

Suppose the only mutable memory consists of N readings updated together each round. Each updated reading independently undergoes uniform replacement with probability 1−r, independently across rounds. The update rule has no external access to the learned phase. Even if it mixes the readings perfectly, a complete reset occurs with probability (1−r)ᴺ per round.

Couple two initial memories of different phases using the same reset flags, replacement values and subsequent randomness. At the first complete reset their states agree forever. Thus the difference in probability of any given output event after t rounds is at most

    [1 − (1−r)ᴺ]ᵗ.

For fixed finite N and r < 1 this tends to zero. The bound can be very loose. It gives no lower bound on the useful lifetime. A protected reader storing the phase separately would violate the premise. This argument uses neither the tree independence assumption nor the particular voting rule.

**Thesis.** A defence may become distributed enough to restore a lost response. A useful test would compare local and shared disruption at matched average loss and ask whether the original response returns specifically. The [inherited-stock model](ECHO_DIVISION.md) has no process for replenishing lost coverage. Here a surviving phase reference and a supplied reader allow amplification. Acquisition of the reader, resource renewal and biological internalisation remain open.

## Checks

[Lean](../lean/mathlib/Unification/Signalling/EchoRegeneration.lean) connects the existing vote to five times the new bias, proves zero invariance, factors the change and verifies the strict threshold for the first step. The limiting argument, common-coin control and finite-population bound are on paper. Run `lake build Unification.Signalling.EchoRegeneration` from `lean/mathlib`.

[Exact enumeration](../checks/verify_echo_regeneration.py) sums all 125 triples at 494 pairs of fixed point and surviving fraction, including equality checks. It evaluates the three examples for all five learned phases. Run `python3 -B checks/verify_echo_regeneration.py` from the repository root.
