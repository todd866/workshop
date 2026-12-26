import DimensionalUnification.Hangs.ExternalFieldEffect

/-!
# Transient dimension, scaling exponents, patch isotropy, and hysteresis wakes

Formalises the exact analytical pillars behind the four discovery tracks in `rust/dm-landscape`:

1. **Boundary scaling exponent (`dim_exponent_one_minus_inv`):**
   `alphaDim D = 1 - 1 / D` equals `1/2` at `D = 2`, equals `2/3` at `D = 3`, and is strictly
   increasing for `D > 0` — separating 2D dark-matter scaling (`0.50`) from 3D (`0.67`).
2. **Off-prime detuning crossover (`off_prime_detuning_crossover_time`):**
   an oscillator detuned by `δ > 0` from a prime product remains within tolerance `ε` for every
   observation window `T < ε / δ` and winds past half a turn once `T > π / δ`.
3. **Nematic order parameter (`nematic_order_bounds_isotropy`):**
   `nematicOrder c = (3 c² - 1) / 2` lies in `[-1/2, 1]` on `[-1, 1]`, hits `1` iff `c = ±1`
   (collapsed flat sheet), and vanishes at the isotropic magic cosine `c = √(1/3)`.
4. **Closed-sphere quadrupole cancellation (`closed_sphere_locally_2d_zero_quadrupole`):**
   a locally 2D closed `S²` shell with isotropic variance `(s, s, s)` has identically zero
   traceless quadrupole tensor.
5. **Hysteresis wake offset (`hysteresis_wake_offset_positive`):**
   a pinned 2D gravitational wake relaxing on timescale `τ > 0` at relative speed `v > 0` satisfies
   `0 < hysteresisWakeOffset v τ t < v * τ` and grows strictly with `t` toward saturation `v * τ`.

**What is taken.** Idealised scaling laws, phase-drift kinematics, nematic order metric, and
exponential relaxation kernel (all stress-tested numerically with zero hand-coded scorecards in
`rust/dm-landscape/`).

**What is not shown.** Microscopic derivation of why the oscillator spectrum sits at logarithms of
integers rather than arbitrary irrationals, or the exact cosmic `Ω_c h² ≈ 0.12`.
-/

namespace DimensionalUnification.Hangs.TransientDimensionAndPatches

noncomputable section

/-- Dimension-dependent dark-to-baryonic mass scaling exponent `1 - 1 / D`. -/
def alphaDim (D : ℝ) : ℝ := 1 - 1 / D

/-- **The exponent `1 - 1 / D` equals `1/2` at `D = 2`, `2/3` at `D = 3`, and rises strictly.** -/
theorem dim_exponent_one_minus_inv :
    alphaDim 2 = 1 / 2 ∧
    alphaDim 3 = 2 / 3 ∧
    (∀ D₁ D₂ : ℝ, 0 < D₁ → D₁ < D₂ → alphaDim D₁ < alphaDim D₂) := by
  refine ⟨by norm_num [alphaDim], by norm_num [alphaDim], ?_⟩
  intro D₁ D₂ h1 h12
  unfold alphaDim
  have hinv : 1 / D₂ < 1 / D₁ := one_div_lt_one_div_of_lt h1 h12
  linarith

/-- **Off-prime detuning looks lower-dimensional below `ε / δ` and winds open past `π / δ`.** -/
theorem off_prime_detuning_crossover_time {δ ε : ℝ} (hδ : 0 < δ) (_hε : 0 < ε) :
    (∀ T : ℝ, 0 ≤ T → T < ε / δ → δ * T < ε) ∧
    (∀ T : ℝ, Real.pi / δ < T → Real.pi < δ * T) := by
  constructor
  · intro T _hT hlt
    have := (lt_div_iff₀ hδ).mp hlt
    linarith
  · intro T hgt
    have := (div_lt_iff₀ hδ).mp hgt
    linarith

/-- Maier-Saupe uniaxial nematic order parameter `S₂(c) = (3 c² - 1) / 2`. -/
def nematicOrder (c : ℝ) : ℝ := (3 * c ^ 2 - 1) / 2

/-- **Nematic order bounds `[-1/2, 1]`, sheet collapse iff `c = ±1`, isotropic zero at `√(1/3)`.** -/
theorem nematic_order_bounds_isotropy :
    (∀ c : ℝ, -1 ≤ c → c ≤ 1 → -(1 / 2 : ℝ) ≤ nematicOrder c ∧ nematicOrder c ≤ 1) ∧
    (∀ c : ℝ, nematicOrder c = 1 ↔ c = 1 ∨ c = -1) ∧
    nematicOrder (Real.sqrt (1 / 3)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hlo hhi
    unfold nematicOrder
    constructor <;> nlinarith
  · intro c
    unfold nematicOrder
    constructor
    · intro h
      have hsq : c ^ 2 = 1 := by linarith
      exact sq_eq_one_iff.mp hsq
    · rintro (rfl | rfl) <;> norm_num
  · unfold nematicOrder
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    norm_num

/-- Diagonal entries of the traceless quadrupole moment tensor. -/
def quadrupoleDiag (a b c : ℝ) : ℝ × ℝ × ℝ :=
  (a - (a + b + c) / 3, b - (a + b + c) / 3, c - (a + b + c) / 3)

/-- **A closed isotropic 2D `S²` shell has identically zero traceless quadrupole moment.** -/
theorem closed_sphere_locally_2d_zero_quadrupole (s : ℝ) :
    quadrupoleDiag s s s = (0, 0, 0) := by
  unfold quadrupoleDiag
  ext <;> dsimp <;> ring

/-- Hysteresis wake offset `v τ (1 - exp(-t / τ))` for a relaxing 2D pinning potential. -/
def hysteresisWakeOffset (v τ t : ℝ) : ℝ := v * τ * (1 - Real.exp (-t / τ))

/-- **A relaxing hysteresis wake creates a strictly positive, bounded, growing offset.** -/
theorem hysteresis_wake_offset_positive {v τ : ℝ} (hv : 0 < v) (hτ : 0 < τ) :
    (∀ t : ℝ, 0 < t → 0 < hysteresisWakeOffset v τ t ∧ hysteresisWakeOffset v τ t < v * τ) ∧
    (∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ →
      hysteresisWakeOffset v τ t₁ < hysteresisWakeOffset v τ t₂) := by
  have hvτ : 0 < v * τ := mul_pos hv hτ
  constructor
  · intro t ht
    unfold hysteresisWakeOffset
    have hneg : -t / τ < 0 := div_neg_of_neg_of_pos (by linarith) hτ
    have hexp_lt : Real.exp (-t / τ) < 1 := Real.exp_lt_one_iff.mpr hneg
    have hexp_pos : 0 < Real.exp (-t / τ) := Real.exp_pos _
    constructor
    · exact mul_pos hvτ (by linarith)
    · have : v * τ * (1 - Real.exp (-t / τ)) < v * τ * 1 :=
        mul_lt_mul_of_pos_left (by linarith) hvτ
      linarith
  · intro t₁ t₂ _h1 h12
    unfold hysteresisWakeOffset
    have hlt_arg : -t₂ / τ < -t₁ / τ := div_lt_div_of_pos_right (by linarith) hτ
    have hexp : Real.exp (-t₂ / τ) < Real.exp (-t₁ / τ) := Real.exp_lt_exp.mpr hlt_arg
    exact mul_lt_mul_of_pos_left (by linarith) hvτ

end

end DimensionalUnification.Hangs.TransientDimensionAndPatches

#print axioms DimensionalUnification.Hangs.TransientDimensionAndPatches.dim_exponent_one_minus_inv
#print axioms DimensionalUnification.Hangs.TransientDimensionAndPatches.off_prime_detuning_crossover_time
#print axioms DimensionalUnification.Hangs.TransientDimensionAndPatches.nematic_order_bounds_isotropy
#print axioms DimensionalUnification.Hangs.TransientDimensionAndPatches.closed_sphere_locally_2d_zero_quadrupole
#print axioms DimensionalUnification.Hangs.TransientDimensionAndPatches.hysteresis_wake_offset_positive
