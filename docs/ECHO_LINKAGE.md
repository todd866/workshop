# Can two losing changes assemble into a successful reader?

Start with two separate variants of the [gate game](ECHO_SPONSOR.md). One pays for wider passage. The other changes how it remembers a transfer. Each loses when rare among passive copiers. A small amount of mixing can bring the two together. The same process can also separate them.

## What gets inherited?

Use an infinite, randomly matched population. The four types are passive copier, passive reset, paying copier and paying reset. Each generation starts a fresh gate contest. Weight each type by its expected probability of a correct decision less its payment, then normalise. This choice of reproductive weight is an assumption. The gate is shared for a single encounter. Offspring inherit the payment and memory rules, without any prior resource state.

With probability 1−r draw one parent for both rules. With probability r draw parents independently for the two rules. No new mutation follows the initial pulse. If a, b, c and d are the four frequencies after weighting, the combined type has next frequency

    (1−r)d + r(b+d)(c+d) = d + r(bc−ad).

This identity gives the source from separated variants and the loss from breaking existing associations. The model assumes the two initial variants already exist.

## The rare threshold

Use error units of 2⁻⁴⁴ as before. Write W = 2⁴⁴ − 3378606768128 for the resident reproductive weight in those units. The combined type gains D = 1022633676 − fee when rare. In the interior of the acquisition barrier, 778567680 < fee < 1022633676, the two single variants decline to first order. A rare combined type has linear multiplier v = (1−r)(W+D)/W. It exceeds one exactly when

    r < D/(W+D).

For a fee of 900000000 the threshold is about 0.000008628. Its small size reflects the small decision advantage relative to the chosen baseline reproductive weight. Changing that baseline changes the threshold.

Start instead with frequency e of each single variant and no combined type. Let u be the product of the two single growth factors at the resident state. To first order their frequencies after n updates are e times the respective factors to power n. Consequently the coefficient Z of e² in the combined frequency obeys

    Z₀ = 0
    Zₙ₊₁ = v Zₙ + r uⁿ⁺¹
    (v−u) Zₙ = r u (vⁿ−uⁿ).

With no mixing, the combined type stays absent. With positive mixing it appears at second order. The expansion is for each fixed n and does not establish long-run persistence.

## What happens beyond the rare approximation?

The full nonlinear simulation starts with 98% passive copiers and 1% of each single variant at the fee above. Entries are fractions of the population carrying both changes.

| Mixing | 100,000 updates | 1,000,000 | 3,000,000 |
|---|---:|---:|---:|
| None | 0 | 0 | 0 |
| Half the threshold | 0.00002164 | 0.001078 | 0.07155 |
| Twice the threshold | 0.00003662 | 1.97 × 10⁻⁸ | 6.30 × 10⁻¹⁶ |

The higher mixing rate initially produces more combined readers. Later the ranking reverses. These are floating-point trajectories. A finite population could lose both initial variants before they ever meet. No time calibration or convergence claim follows.

[Lean](../lean/mathlib/Unification/Signalling/EchoLinkage.lean) verifies the inherited weights, mixing identity, growth inequality, quadratic source expansion and recurrence identity. The [checker](../checks/verify_echo_linkage.py) expands the full frequency update through degree two using exact fractions at three fees and six mixing rates for twelve steps, then runs the three nonlinear trajectories.

Run `python3 -B checks/verify_echo_linkage.py` from the root and `lake build Unification.Signalling.EchoLinkage` in `lean/mathlib`.

The [finite population test](ECHO_FIRST_BIRTH.md) bounds the probability of ever producing one combined offspring.

**Thesis.** The conditions that bring a reader and its supporting resource pathway together can differ from those that preserve their association. This example gives both effects to a single inheritance process.
