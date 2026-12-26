import DimensionalUnification.Hangs.PartialDimensionAndBraids

/-!
# Misaligned matter and high-dimensional threshold bifurcation

Formalises the mechanism where a single isotropic high-dimensional oscillatory substrate splits
into visible `3+1`-aligned baryons, grazing borderline modes, and self-collisionless dark matter:

1. **Alignment-invariant gravity (`crust_alignment_gravity_invariant`):**
   for any crust/off-crust energy split `α + β = 1` (`0 ≤ α, 0 ≤ β`), total gravitational load
   `G * (α + β) = G` is completely independent of alignment.
2. **Self-collisionless high-D bulk (`highd_bulk_is_self_collisionless`):**
   in total dimension `D` with crust dimension `d_c`, bulk-bulk expected squared overlap
   `1 / (D - d_c)` falls strictly below crust-crust overlap `1 / d_c` once `2 * d_c < D`, and
   vanishes below any positive cross-section ceiling `ε > 0` for large enough `D`.
3. **Threshold bifurcation (`alignment_threshold_bifurcation`):**
   under `lockDrift K αc γ α = K * α * (1 - α) * (α - αc) - γ * α`, packets below threshold
   (`0 < α < αc`) drain toward `α = 0` (misaligned dark branch), while packets above threshold
   (`αc < α < 1`, zero damping `γ = 0`) snap upward to `α = 1` (locked `3+1` baryon branch).
4. **Haar crust-minority bound (`haar_crust_minority_bound`):**
   for tolerance `0 < ε ≤ π/2` across `d ≥ 3` independent modes, at most `1/8` of uniform phase
   configurations align with the crust, leaving at least `7/8` misaligned.
5. **Partial-alignment fractional dimension (`partial_alignment_fractional_dim`):**
   for `1/2 < α < 1`, setting `lam = (1 - α) / α ∈ (0, 1)` puts `effDim4 lam` strictly inside
   `(3, 4)` via `partial_dimension_interpolates_3_to_4`.

**What is taken.** Idealised effective drift form `lockDrift` and classical high-D sphere overlap
scaling `1 / (D - d_c)`.

**What is not shown.** The exact `(D, αc)` pair fixing `Ω_c / Ω_b ≈ 5.39` or CMB acoustic peaks.
-/

namespace DimensionalUnification.Hangs.MisalignedMatter

open DimensionalUnification.Hangs.PartialDimensionAndBraids

noncomputable section

/-- **Total gravitational load is invariant under crust/off-crust alignment.** -/
theorem crust_alignment_gravity_invariant {G α β : ℝ} (hsum : α + β = 1) :
    G * (α + β) = G := by
  rw [hsum, mul_one]

/-- **High-D bulk modes become arbitrarily self-collisionless.** Bulk-bulk overlap `1 / (D - d_c)`
lies strictly below crust-crust overlap `1 / d_c` when `2 * d_c < D`, and drops below any `ε > 0`
for sufficiently large `D`. -/
theorem highd_bulk_is_self_collisionless {d_c : ℕ} (hd : 0 < d_c) :
    (∀ D : ℕ, 2 * d_c < D → (1 : ℝ) / ((D - d_c : ℕ) : ℝ) < (1 : ℝ) / (d_c : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      d_c < D ∧ (1 : ℝ) / ((D - d_c : ℕ) : ℝ) < ε) := by
  constructor
  · intro D hD
    have hpos_dc : (0 : ℝ) < (d_c : ℝ) := Nat.cast_pos.mpr hd
    have hlt_nat : d_c < D - d_c := by omega
    have hlt_r : (d_c : ℝ) < ((D - d_c : ℕ) : ℝ) := by exact_mod_cast hlt_nat
    exact one_div_lt_one_div_of_lt hpos_dc hlt_r
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨d_c + N + 1, fun D hD => ?_⟩
    have hlt : d_c < D := by omega
    refine ⟨hlt, ?_⟩
    have hN_le : N ≤ D - d_c := by omega
    have hpos_sub : (0 : ℝ) < ((D - d_c : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hgt : 1 / ε < ((D - d_c : ℕ) : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hN_le)
    have hmul : 1 < ε * ((D - d_c : ℕ) : ℝ) := by
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    exact (div_lt_iff₀ hpos_sub).mpr (by linarith)

/-- Effective locking drift separating misaligned dark (`α = 0`) and aligned baryon (`α = 1`) branches. -/
def lockDrift (K αc γ α : ℝ) : ℝ := K * α * (1 - α) * (α - αc) - γ * α

/-- **Threshold bifurcation into aligned (`α = 1`) and misaligned (`α = 0`) matter.** -/
theorem alignment_threshold_bifurcation {K αc γ : ℝ}
    (hK : 0 < K) (hα0 : 0 < αc) (hα1 : αc < 1) (hγ : 0 ≤ γ) :
    lockDrift K αc γ 0 = 0 ∧
    lockDrift K αc 0 1 = 0 ∧
    (∀ α : ℝ, 0 < α → α < αc → lockDrift K αc γ α < 0) ∧
    (∀ α : ℝ, αc < α → α < 1 → 0 < lockDrift K αc 0 α) := by
  refine ⟨by simp [lockDrift], by simp [lockDrift], ?_, ?_⟩
  · intro α h0 hlt
    unfold lockDrift
    have h1 : 0 < 1 - α := by linarith
    have hneg : K * α * (1 - α) * (α - αc) < 0 := by
      have hp : 0 < K * α * (1 - α) := mul_pos (mul_pos hK h0) h1
      have hn : α - αc < 0 := by linarith
      exact mul_neg_of_pos_of_neg hp hn
    have hsub : 0 ≤ γ * α := mul_nonneg hγ h0.le
    linarith
  · intro α hgt h1
    unfold lockDrift
    have h0 : 0 < α := by linarith
    have h1m : 0 < 1 - α := by linarith
    have hpos : 0 < K * α * (1 - α) * (α - αc) :=
      mul_pos (mul_pos (mul_pos hK h0) h1m) (sub_pos.mpr hgt)
    linarith

/-- **Most random phase states miss a `3+1` crust.** For tolerance `0 < ε ≤ π / 2` and `d ≥ 3`,
at most `1/8` of uniform configurations align, leaving at least `7/8` misaligned. -/
theorem haar_crust_minority_bound {ε : ℝ} (hε : 0 < ε) (hle : ε ≤ Real.pi / 2)
    {d : ℕ} (hd : 3 ≤ d) :
    (ε / Real.pi) ^ d ≤ 1 / 8 ∧ 7 / 8 ≤ 1 - (ε / Real.pi) ^ d := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnn : 0 ≤ ε / Real.pi := (div_pos hε hpi).le
  have hhalf : ε / Real.pi ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hpi (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hpow_mono : (ε / Real.pi) ^ d ≤ (1 / 2 : ℝ) ^ d := pow_le_pow_left₀ hnn hhalf d
  have hpow_dec : (1 / 2 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ 3 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
  have hle8 : (ε / Real.pi) ^ d ≤ 1 / 8 := by linarith [show ((1 / 2 : ℝ) ^ 3) = 1 / 8 by norm_num]
  exact ⟨hle8, by linarith⟩

/-- **Borderline partial alignment occupies fractional dimension `(3, 4)`.** -/
theorem partial_alignment_fractional_dim {α : ℝ} (hlo : 1 / 2 < α) (hhi : α < 1) :
    let lam := (1 - α) / α
    0 < lam ∧ lam < 1 ∧ 3 < effDim4 lam ∧ effDim4 lam < 4 := by
  intro lam
  have hα : 0 < α := by linarith
  have hlam0 : 0 < lam := div_pos (by linarith) hα
  have hlam1 : lam < 1 := (div_lt_one hα).mpr (by linarith)
  have hinterp := partial_dimension_interpolates_3_to_4.2.2.1 lam hlam0 hlam1
  exact ⟨hlam0, hlam1, hinterp.1, hinterp.2⟩

end

end DimensionalUnification.Hangs.MisalignedMatter

#print axioms DimensionalUnification.Hangs.MisalignedMatter.crust_alignment_gravity_invariant
#print axioms DimensionalUnification.Hangs.MisalignedMatter.highd_bulk_is_self_collisionless
#print axioms DimensionalUnification.Hangs.MisalignedMatter.alignment_threshold_bifurcation
#print axioms DimensionalUnification.Hangs.MisalignedMatter.haar_crust_minority_bound
#print axioms DimensionalUnification.Hangs.MisalignedMatter.partial_alignment_fractional_dim
