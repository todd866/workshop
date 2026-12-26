import DimensionalUnification.Hangs.SaturationHorizon

/-!
# Dark matter as 2D collapsed substrate: formal bridge

This file connects the numerical dark-substrate simulation suite (`rust/dark-substrate`) to the
existing `SaturationHorizon` / `ModeSaturation` / `S6.newtonG` spine.

Two candidate 2D-collapsed-substrate mechanisms are formalised at the analytical level:

* **2D harmonic potential vs. 3D harmonic potential** (`twoD_harmonic_flat_rotation`,
  `threeD_keplerian_decay`): a flux pinned into a 2D sheet obeys the 2D Laplace equation and gives
  a logarithmic potential `v₀² log r` whose circular speed squared `r Φ'(r) = v₀²` is constant
  (flat rotation curve), whereas an unpinned 3D point source gives `-GM/r` with Keplerian falloff
  `r Φ'(r) = GM / r`.
* **Baryonic Tully–Fisher scaling** (`btfr_fourth_power`): when the asymptotic 2D pinned flux sets
  `v₀² = √(G M a₀)`, the fourth power of velocity scales strictly linearly with baryonic mass
  (`v₀⁴ = G M a₀`).
* **Three-phase dark-to-visible ratio** (`three_phase_dark_ratio`): on the simplex `p + q + f = 1`
  of 3D-recorded (`p`), 2D-collapsed (`q`), and bulk (`f`) substrate fractions, saturating `p` at
  `p_max` makes `q / p_max` grow strictly with any transfer out of the bulk into 2D-collapsed form.
* **Additive room and coupling dilution across disjoint 2D pockets** (`twoD_pocket_area_excess`):
  joining a visible mode set `s₁` with a disjoint collapsed pocket set `s₂` adds their horizon
  phase rooms (`modeRoom (s₁ ∪ s₂) = modeRoom s₁ + modeRoom s₂`) and strictly lowers the
  combined coupling `newtonG ħ (modeRoom (s₁ ∪ s₂)) < newtonG ħ (modeRoom s₁)`.

**What is taken.** The classical identifications of circular velocity squared with `r Φ'(r)`, the
empirical acceleration scale `a₀` in `btfr_fourth_power`, and the premises of `SaturationHorizon`.

**What is not shown.** The cosmic abundance `Ω_c h² ≈ 0.12`, the CMB acoustic peak ratios, or
why galactic halos select a specific 2D-pinned transition scale `a₀ ≈ 1.2 × 10⁻¹⁰ m s⁻²`.
-/

namespace DimensionalUnification.Hangs.CollapsedSubstrate2D

open DimensionalUnification.S6 DimensionalUnification.Hangs.SaturationHorizon

noncomputable section

/-- Logarithmic gravitational potential of a 2D harmonic (sheet-pinned) source. -/
def pot2D (v₀ r : ℝ) : ℝ := v₀ ^ 2 * Real.log r

/-- Newtonian gravitational potential of a 3D harmonic (point) source. -/
def pot3D (GM r : ℝ) : ℝ := -(GM / r)

/-- **2D harmonic potential yields a flat rotation curve.** At every radius `r > 0`, the radial
acceleration `Φ'(r)` is `v₀² / r`, so circular speed squared `r · Φ'(r) = v₀²` is independent of
radius. -/
theorem twoD_harmonic_flat_rotation (v₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (pot2D v₀) (v₀ ^ 2 / r) r ∧ r * deriv (pot2D v₀) r = v₀ ^ 2 := by
  have hd : HasDerivAt (pot2D v₀) (v₀ ^ 2 / r) r := by
    have hlog : HasDerivAt Real.log r⁻¹ r := Real.hasDerivAt_log hr.ne'
    have hmul : HasDerivAt (fun x => v₀ ^ 2 * Real.log x) (v₀ ^ 2 * r⁻¹) r :=
      hlog.const_mul (v₀ ^ 2)
    convert hmul using 1
    · ext x; rfl
    · rw [div_eq_mul_inv]
  refine ⟨hd, ?_⟩
  rw [hd.deriv]
  field_simp [hr.ne']

/-- **3D harmonic potential yields Keplerian decay.** At every radius `r > 0`, `Φ'(r) = GM / r²`,
so circular speed squared `r · Φ'(r) = GM / r` strictly decreases as radius increases. -/
theorem threeD_keplerian_decay {GM r₁ r₂ : ℝ} (hGM : 0 < GM) (hr₁ : 0 < r₁) (h12 : r₁ < r₂) :
    HasDerivAt (pot3D GM) (GM / r₁ ^ 2) r₁ ∧
    r₁ * deriv (pot3D GM) r₁ = GM / r₁ ∧
    r₂ * deriv (pot3D GM) r₂ < r₁ * deriv (pot3D GM) r₁ := by
  have hd : ∀ {r : ℝ}, 0 < r → HasDerivAt (pot3D GM) (GM / r ^ 2) r := by
    intro r hr
    have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr.ne'
    have hmul : HasDerivAt (fun x : ℝ => -(GM * x⁻¹)) (-(GM * -(r ^ 2)⁻¹)) r :=
      (hinv.const_mul GM).neg
    convert hmul using 1
    · ext x; simp [pot3D, div_eq_mul_inv]
    · field_simp [hr.ne']
  have hr₂ : 0 < r₂ := lt_trans hr₁ h12
  have hv1 : r₁ * deriv (pot3D GM) r₁ = GM / r₁ := by
    rw [(hd hr₁).deriv]; field_simp [hr₁.ne']
  have hv2 : r₂ * deriv (pot3D GM) r₂ = GM / r₂ := by
    rw [(hd hr₂).deriv]; field_simp [hr₂.ne']
  refine ⟨hd hr₁, hv1, ?_⟩
  rw [hv1, hv2]
  exact div_lt_div_of_pos_left hGM hr₁ h12

/-- **Baryonic Tully–Fisher fourth-power law.** When a 2D-pinned flux transition fixes the
asymptotic rotation curve via `v₀² = √(G M a₀)`, velocity to the fourth power scales strictly
linearly with baryonic mass `M`. -/
theorem btfr_fourth_power {G M a₀ v₀ : ℝ} (hG : 0 < G) (hM : 0 < M) (ha₀ : 0 < a₀)
    (hv : v₀ ^ 2 = Real.sqrt (G * M * a₀)) :
    v₀ ^ 4 = G * M * a₀ := by
  have hnn : 0 ≤ G * M * a₀ := by positivity
  calc
    v₀ ^ 4 = (v₀ ^ 2) ^ 2 := by ring
    _ = (Real.sqrt (G * M * a₀)) ^ 2 := by rw [hv]
    _ = G * M * a₀ := Real.sq_sqrt hnn

/-- **Three-phase dark-to-visible ratio on the simplex `p + q + f = 1`.** Once the 3D-recorded
fraction `p` is fixed at a positive saturation value, the dark-to-visible ratio `q / p` equals
`(1 - f) / p - 1`, so any decrease in the bulk fraction `f` strictly increases `q / p`.
A representative Planck-like point `(p = 0.049, q = 0.264, f = 0.687)` satisfies `q / p > 5`. -/
theorem three_phase_dark_ratio {p q₁ q₂ f₁ f₂ : ℝ} (hp : 0 < p)
    (h1 : p + q₁ + f₁ = 1) (h2 : p + q₂ + f₂ = 1) (hf : f₂ < f₁) :
    q₁ / p = (1 - f₁) / p - 1 ∧ q₁ / p < q₂ / p ∧
    ((0.264 : ℝ) / 0.049 > 5) := by
  have hq1 : q₁ = 1 - f₁ - p := by linarith
  have hq2 : q₂ = 1 - f₂ - p := by linarith
  refine ⟨?_, ?_, by norm_num⟩
  · rw [hq1]; field_simp [hp.ne']
  · exact div_lt_div_of_pos_right (by linarith) hp

/-- **Additive phase room and coupling dilution across disjoint 2D pockets.** Combining a visible
prime-mode set `s₁` with a disjoint nonempty collapsed-substrate pocket `s₂` adds their saturation
rooms and strictly lowers the combined gravitational coupling `newtonG ħ (modeRoom (s₁ ∪ s₂))`. -/
theorem twoD_pocket_area_excess [DecidableEq Nat.Primes] {s₁ s₂ : Finset Nat.Primes}
    (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty) (hdisj : Disjoint s₁ s₂)
    {ħ : ℝ} (hħ : 0 < ħ) :
    modeRoom (s₁ ∪ s₂) = modeRoom s₁ + modeRoom s₂ ∧
    modeRoom s₁ < modeRoom (s₁ ∪ s₂) ∧
    newtonG ħ (modeRoom (s₁ ∪ s₂)) < newtonG ħ (modeRoom s₁) := by
  have hadd : modeRoom (s₁ ∪ s₂) = modeRoom s₁ + modeRoom s₂ := by
    simp [modeRoom, Finset.sum_union hdisj]
  have hpos1 : 0 < modeRoom s₁ := modeRoom_pos hs₁
  have hpos2 : 0 < modeRoom s₂ := modeRoom_pos hs₂
  have hlt : modeRoom s₁ < modeRoom (s₁ ∪ s₂) := by linarith
  have hG : newtonG ħ (modeRoom (s₁ ∪ s₂)) < newtonG ħ (modeRoom s₁) := by
    unfold newtonG
    have hd1 : 0 < 4 * ħ * modeRoom s₁ := by positivity
    have hd2 : 4 * ħ * modeRoom s₁ < 4 * ħ * modeRoom (s₁ ∪ s₂) := by nlinarith
    exact one_div_lt_one_div_of_lt hd1 hd2
  exact ⟨hadd, hlt, hG⟩

end

end DimensionalUnification.Hangs.CollapsedSubstrate2D

#print axioms DimensionalUnification.Hangs.CollapsedSubstrate2D.twoD_harmonic_flat_rotation
#print axioms DimensionalUnification.Hangs.CollapsedSubstrate2D.threeD_keplerian_decay
#print axioms DimensionalUnification.Hangs.CollapsedSubstrate2D.btfr_fourth_power
#print axioms DimensionalUnification.Hangs.CollapsedSubstrate2D.three_phase_dark_ratio
#print axioms DimensionalUnification.Hangs.CollapsedSubstrate2D.twoD_pocket_area_excess
