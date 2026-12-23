import DimensionalUnification.Hangs.PhaseCut
import DimensionalUnification.Hangs.Pinned
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Light, clocks and horizons

A wave of energy `E` and momentum `p` has the mass `m`, with `m² = E² - p²`. Its **share** is `m / E`: how much of its energy takes part in the
form of oscillation that is space and time. (Units: `c = 1`, and `ħ = 1` up to the last part.)

**A clock is the wave's own phase.**
* `phase_along`: along its own path, a wave turns through the phase `share · m` for each unit of outside time. This is quantum mechanics' phase
  `E t - p x`, and relativity's clock, in one line.
* `share_moving`: the share is `√(1 - v²)`, the rate of a moving clock. `share_held`: near a round mass, the share of what has fallen from far
  away is the rate of a clock held there.
* `share_eq_zero_iff`: the share is nothing exactly for light. So light has no clock: `light_still`, its phase does not turn along its path.

**A clock is a relation.**
* `lights_mass`: waves of light together have a mass, which is made up of what each pair has between them.
* `lights_no_clock_iff`: **they have none exactly when they all go the same way.** So parts with no clock can make a whole that has one.

**A horizon is made of light, all going one way.** So it has no clock of its own.
* `gain_eq`: join a wave with the light `k` of a horizon. The `gain` in `m²` is twice what the wave has against `k`.
* `crosses_eq`: **the energy that crosses a horizon is the sum of `(gain/2)²`** over the waves.
* `einstein_iff_gain`: **Einstein's equation holds exactly when each horizon's area changes in proportion to that sum.** The size of the change is
  `2π c / (ħ η)` for each unit, with `G = 1 / (4 ħ η)`.

**What is taken.** Relativity's `m² = E² - p²`, and quantum mechanics' `E t - p x` for the phase. For `share_held`, Schwarzschild's solution. That the
energy and momentum at each point are those of finitely many waves, each counted as `p p`. That light is focused by curvature.

**What is known already.** Each line about mass, phase and clocks is standard: that a mass is a clock is de Broglie's (1924), and the argument
from horizons to Einstein's equation is Jacobson's (1995). **The reading** is that `m / E` is the share in one form of oscillation of the whole.

**What it does and does not do.** The state of the whole is not in this file. A wave here is an energy and a momentum, and nothing yet says what
they are for a given state. That is the join still to be made. `einstein_iff_gain` is `einstein_iff_phase` with the crossing energy written
out, so its condition is as strong as Einstein's equation. The light `k` may be taken at any length, so only the proportion between the
area and the gain means anything. `waves` lets a wave have any energy and momentum, and never gives negative energy along light.

`Jammed` says what a horizon can take before space and time lose the lead. This file says what a horizon is made of. They are two views of
the same surfaces, and neither is derived from the other.

**What is not shown.** That space and time are such a form. What the waves are in terms of the prime modes. The size of `η`, and so of `G`.
The share is between a wave and whoever measures `E`: a wave has all of it for itself.
-/

namespace DimensionalUnification.Light

open scoped InnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ## A clock is the wave's own phase -/

/-- The mass squared of energy `E` and momentum `p`. -/
def massSq (E : ℝ) (p : V) : ℝ := E ^ 2 - ‖p‖ ^ 2

/-- The mass. -/
def mass (E : ℝ) (p : V) : ℝ := √(massSq E p)

/-- **The share** of the energy that is mass. -/
def share (E : ℝ) (p : V) : ℝ := mass E p / E

/-- **The share is the rate of the moving clock**: `v = p / E` is the velocity. -/
theorem share_moving {E : ℝ} (hE : 0 < E) (p : V) : share E p = √(1 - ‖E⁻¹ • p‖ ^ 2) := by
  have h : 1 - ‖E⁻¹ • p‖ ^ 2 = massSq E p / E ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hE).le, massSq]
    field_simp
  rw [h, Real.sqrt_div' _ (sq_nonneg E), Real.sqrt_sq hE.le, share, mass]

/-- **Near a round mass `m`**, what has fallen from far away passes the sphere of size `radius m r` with `v² = 2 m / radius`. Its share is then the
rate of a clock held there (`Pinned.rate`). At the horizon, `r = m / 2`, both are nothing. -/
theorem share_held {E m r : ℝ} (hE : 0 < E) (hm : 0 ≤ m) (hr : 0 < r) (out : m / 2 ≤ r) (p : V)
    (fall : ‖E⁻¹ • p‖ ^ 2 = 2 * m / Pinned.radius m r) : share E p = Pinned.rate m r := by
  have h : 0 ≤ Pinned.rate m r := by
    unfold Pinned.rate
    have : m / (2 * r) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    exact div_nonneg (by linarith) (by positivity)
  rw [share_moving hE, fall, ← Real.sqrt_sq h]
  congr 1
  have : 2 * r + m ≠ 0 := by positivity
  unfold Pinned.radius Pinned.rate
  field_simp
  ring

/-- **The clock is the phase.** Along the wave's own path `x = v t`, the phase `E t - p x` is `share · m · t`. -/
theorem phase_along {E : ℝ} (hE : 0 < E) {p : V} (hp : ‖p‖ ≤ E) (t : ℝ) :
    E * t - ⟪p, t • E⁻¹ • p⟫_ℝ = share E p * mass E p * t := by
  have h : 0 ≤ massSq E p := sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg p) hp 2)
  have e : share E p * mass E p = massSq E p / E := by
    rw [share, div_mul_eq_mul_div, mass, Real.mul_self_sqrt h]
  rw [e, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, massSq]
  field_simp

omit [InnerProductSpace ℝ V] in
/-- **Only light has no share.** -/
theorem share_eq_zero_iff {E : ℝ} (hE : 0 < E) {p : V} (hp : ‖p‖ ≤ E) : share E p = 0 ↔ ‖p‖ = E := by
  have h : 0 ≤ massSq E p := sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg p) hp 2)
  rw [share, div_eq_zero_iff, or_iff_left hE.ne', mass, Real.sqrt_eq_zero h, massSq, sub_eq_zero,
    sq_eq_sq₀ hE.le (norm_nonneg p), eq_comm]

/-- **Light stands still in phase** along its own path. -/
theorem light_still {p : V} (hp : p ≠ 0) (t : ℝ) : ‖p‖ * t - ⟪p, t • ‖p‖⁻¹ • p⟫_ℝ = 0 := by
  rw [phase_along (norm_pos_iff.2 hp) le_rfl, (share_eq_zero_iff (norm_pos_iff.2 hp) le_rfl).2 rfl, zero_mul, zero_mul]

/-! ## A clock is a relation -/

variable {ι : Type*} (s : Finset ι) (p : ι → V)

/-- **The mass of many waves of light** is made up of what each pair has between them. -/
theorem lights_mass : massSq (∑ i ∈ s, ‖p i‖) (∑ i ∈ s, p i) = ∑ i ∈ s, ∑ j ∈ s, (‖p i‖ * ‖p j‖ - ⟪p i, p j⟫_ℝ) := by
  rw [massSq, ← real_inner_self_eq_norm_sq, sum_inner, sq, Finset.sum_mul_sum]
  simp only [inner_sum, Finset.sum_sub_distrib]

/-- **Light has no clock exactly when it all goes one way.** -/
theorem lights_no_clock_iff : massSq (∑ i ∈ s, ‖p i‖) (∑ i ∈ s, p i) = 0 ↔ ∀ i ∈ s, ∀ j ∈ s, SameRay ℝ (p i) (p j) := by
  have pos : ∀ i j, 0 ≤ ‖p i‖ * ‖p j‖ - ⟪p i, p j⟫_ℝ := fun i j => sub_nonneg.2 (real_inner_le_norm _ _)
  rw [lights_mass, Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => pos i j]
  refine forall₂_congr fun i _ => ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => pos i j]
  refine forall₂_congr fun j _ => ?_
  rw [sub_eq_zero, eq_comm, inner_eq_norm_mul_iff_real, sameRay_iff_norm_smul_eq, eq_comm]

/-! ## A horizon is made of light, all going one way -/

open Matrix DimensionalUnification.S3 DimensionalUnification.S6 DimensionalUnification.Chain DimensionalUnification.Geometry
open DimensionalUnification.Geometry.Spacetime

variable {d : ℕ}

/-- The mass squared of a wave of energy and momentum `P`. -/
def mSq (P : Fin d → ℝ) : ℝ := -minkowskiForm P P

/-- What the mass squared gains when the wave is joined with the light `k`. -/
def gain (P k : Fin d → ℝ) : ℝ := mSq (P + k) - mSq P

theorem form_comm (a b : Fin d → ℝ) : minkowskiForm a b = minkowskiForm b a := by
  unfold minkowskiForm
  rw [dotProduct_mulVec, ← mulVec_transpose, (minkowskiMatrix_isSymm d).eq, dotProduct_comm]

theorem gain_eq (P : Fin d → ℝ) {k : Fin d → ℝ} (hk : IsNull k) : gain P k = -2 * minkowskiForm k P := by
  have h := hk.1
  have c := form_comm P k
  unfold gain mSq minkowskiForm at *
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  linarith

/-- The energy and momentum of a finite number of waves. -/
def waves (P : ι → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ i ∈ s, vecMulVec (minkowskiMatrix d *ᵥ P i) (minkowskiMatrix d *ᵥ P i)

/-- **What crosses is what is gained.** -/
theorem crosses_eq (P : ι → Fin d → ℝ) {k : Fin d → ℝ} (hk : IsNull k) :
    k ⬝ᵥ (waves s P *ᵥ k) = ∑ i ∈ s, (gain (P i) k / 2) ^ 2 := by
  rw [waves, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vecMulVec_mulVec, gain_eq _ hk, minkowskiForm]
  simp only [dotProduct_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  rw [dotProduct_comm (minkowskiMatrix d *ᵥ P i) k]
  ring

/-- **Einstein's equation, from waves and light.** It holds exactly when the area of every small horizon changes in proportion to what the waves
there gain with its light. -/
theorem einstein_iff_gain (S : Spacetime d) (K : Scales d) (hd : 3 ≤ d) (P : Vec d → ι → Fin d → ℝ)
    (made : ∀ x, S.That x = waves s (P x)) :
    (∀ x k, IsNull k → K.η * S.deltaA K.c x k = 2 * Real.pi * K.c / K.ħ * ∑ i ∈ s, (gain (P x i) k / 2) ^ 2) ↔
      ∃ Λ : ℝ, ∀ a b, einsteinTensor S.metric a b + C Λ * S.metric.g a b =
        C (8 * Real.pi * newtonG K.ħ K.η) * S.T a b := by
  rw [← S.einstein_iff_phase K hd]
  refine forall_congr' fun x => forall_congr' fun k => imp_congr_right fun hk => ?_
  rw [S.phaseAcross_eq, made, crosses_eq s (P x) hk, div_mul_eq_mul_div]

end

end DimensionalUnification.Light

#print axioms DimensionalUnification.Light.phase_along
#print axioms DimensionalUnification.Light.share_eq_zero_iff
#print axioms DimensionalUnification.Light.lights_no_clock_iff
#print axioms DimensionalUnification.Light.einstein_iff_gain
