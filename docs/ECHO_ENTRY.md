# Can separate edits assemble the reader of a three-way relationship?

Yes in the deterministic [three-way gate](ECHO_THREEWAY.md) model with ongoing mutation. Start from any mixture, including entirely passive copiers. The number of uses bought by one payment changes which readers persist.

| Uses per payment | Guaranteed from generation 150,000,006 onwards |
|---|---|
| One | All payers combined stay below 8% |
| Two | All payers combined stay below 18% |
| Three | One paying type alone stays above 63% |

The successful reader monitors X and Z and resets on disagreement. It never monitors Y. The raw pair distributions and its reset frequency are unchanged by funding. Its advantage comes from the alignment of that reset with Y. The guarantee is a conservative deadline for entering a range. The previous 78.08% calculation was an equilibrium without mutation.

## What evolves

Keep the two movement laws, contact costs and 900 million gate fee. Each of three contacts, two response entries and payment can change separately. The wiring index is as in the previous comparison. Add 32 for payment. There are 64 types. Type 53 pays and uses wiring 21. Types 9 and 10 are the best nonpaying single-contact readers when nobody pays.

Against passive copiers, every single edit to type zero initially loses. An unused contact or switch incurs a cost. Resetting unconditionally lowers accuracy. Payment alone leaves the copier's raw XY distribution unchanged and incurs the fee.

For n uses, fitness is n times 2⁴⁴ plus n times the expected per-use saving after contact and switching costs, less the gate fee once for contributors. This fixes a common background per use. Reproduction is proportional to fitness in an infinite, randomly matched population. With probability 1/100000 an offspring flips one uniformly chosen bit. Otherwise it copies the parent. No type is introduced by a separate source.

## A bound valid even when the mixture changes

Take the reference class to be types 9 and 10 together for one or two uses, and type 53 for three. Let c be its fraction and P its common fitness, constant in the payer share x. For each other type i the [checked tables](../lean/mathlib/Unification/Signalling/EchoEntry.lean) supply a positive number vᵢ in units of 10⁻⁸. Set vᵢ = 1 for reference members. Define

    M = max(1, max over nonreference types of pᵢ/(c vᵢ)).

After six steps every type has frequency at least (1/1200000)⁶. From each starting type, choose six steps that flip the differing bits and copy for the rest. Fitness is always above half the global cap. Each prescribed edit or copy therefore carries at least 1/1200000 of its source mass. Sum over initial types. Hence M ≤ 10⁸ × 1200000⁶ at step six.

The table bounds M after one further step by max(1, 0.999999 M). Here is the argument. Put B equal to the sum of vᵢ over payers. For most nonreference types take Fᵢ as the larger endpoint fitness over x in [0,1]. The exceptional type 21 has increasing fitness a+bx. Its frequency in units of cM is z ≤ v₂₁. Since total payer mass is at most cMB, x ≤ B/(B+z). Thus

    z(a+bx) ≤ v₂₁ [a+b B/(B+v₂₁)].

Use the bracket as F₂₁. This step accounts for the effect of nonpaying readers on how often they meet contributors.

Let H = P + 900 million, a verified fitness cap. With i~j meaning a single edit apart, the tables satisfy for every nonreference type

    599994 vᵢ Fᵢ + H Σⱼ~ᵢ vⱼ ≤ 0.999999 × 599994 vᵢ P.

The left side bounds incoming reproductive mass in units of cM/600000. The reference class receives at least 599994 cP/600000 from faithful copies. Normalisation cancels in the ratio. This proves the one-step bound even when several types feed the same variant.

While M remains above one it at least halves every million steps. The initial bound is smaller than 2¹⁵⁰, so 150 blocks suffice. At M = 1 the total payer fraction in the first two cases is at most B/(1+B), using the disjoint reference class. For three uses the reference fraction is at least the reciprocal of the sum of all vᵢ.

[Lean](../lean/mathlib/Unification/Signalling/EchoEntry.lean) checks all 192 rows against the earlier response scores, the share inequalities, the feedback identity and the deadline given the one-step bound. The conversion from reproduction to the ratio inequality is given above. The [exact checker](../checks/verify_echo_entry.py) constructs the tables with integer iteration and verifies the final inequalities independently of how the search converged.

Run `python3 -B checks/verify_echo_entry.py` at the root and `lake build Unification.Signalling.EchoEntry` in `lean/mathlib`.

The [finite population analysis](ECHO_LINEAGE.md) bounds the first appearance of type 53 from two founders.

**Thesis.** Reuse can change whether a population acquires a reader whose return depends on a three-way relationship. The model supplies the movement laws and the editable machinery. It allows arbitrarily small frequencies. Whether finite groups can traverse the same costly intermediates remains open.
