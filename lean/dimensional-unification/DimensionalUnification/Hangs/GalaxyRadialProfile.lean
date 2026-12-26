import DimensionalUnification.Hangs.InteractingFieldCut

/-!
# Within-galaxy radial mass discrepancy and bridge-galaxy transitions

Formalizes the paired within-galaxy test distinguishing a genuine radial transition inside single
disks from a cross-galaxy composition artifact.

1. **Outward growth of mass discrepancy inside a single disk
   (`within_galaxy_discrepancy_rises_outward`):**
   if `0 < gOut < gIn` and `a > 0`, then `mdar gIn a < mdar gOut a`.
2. **Positive within-galaxy log-discrepancy shift (`within_galaxy_log_diff_pos`):**
   if `0 < d₁ < d₂`, then `0 < Real.log d₂ - Real.log d₁`.
3. **Universal RAR yields zero radial residual tilt (`universal_rar_zero_radial_tilt`):**
   if inner and outer mean residuals both vanish, their paired difference is `0`.
4. **Bridge galaxies span the acceleration scale (`bridge_galaxy_spans_scale`):**
   if `a > 0`, `gOut < a`, and `a < gIn`, then `gOut / a < 1 ∧ 1 < gIn / a`.
5. **Positive sample mean from positive paired shifts (`paired_mean_pos_of_all_pos`):**
   if `n > 0` and every term is strictly positive, the arithmetic mean is strictly positive.

**What is taken.** Monotonic decrease of baryonic acceleration with radius inside a disk and
the simple `mdar` relation from `SurfaceBrightnessRAR`.

**What is not shown.** Uniquely ruling out NFW+baryon feedback profiles that also generate
within-galaxy radial transitions (empirical test in `rust/dm-landscape/src/sparc_galaxy_radial.rs`).
-/

namespace DimensionalUnification.Hangs.GalaxyRadialProfile

/-- **Inside a single disk, lower outer acceleration produces a strictly larger mass discrepancy.** -/
theorem within_galaxy_discrepancy_rises_outward {gOut gIn a : ℝ}
    (hg : 0 < gOut) (hlt : gOut < gIn) (ha : 0 < a) :
    SurfaceBrightnessRAR.mdar gIn a < SurfaceBrightnessRAR.mdar gOut a :=
  SurfaceBrightnessRAR.mdar_strict_anti_gbar hg hlt ha

/-- **Logarithmic mass-discrepancy shift is strictly positive whenever `0 < d₁ < d₂`.** -/
theorem within_galaxy_log_diff_pos {d1 d2 : ℝ} (h1 : 0 < d1) (hlt : d1 < d2) :
    0 < Real.log d2 - Real.log d1 :=
  sub_pos.mpr (Real.log_lt_log h1 hlt)

/-- **An exact universal acceleration law gives zero paired outer-minus-inner residual tilt.** -/
theorem universal_rar_zero_radial_tilt {rIn rOut : ℝ} (hIn : rIn = 0) (hOut : rOut = 0) :
    rOut - rIn = 0 := by
  rw [hIn, hOut, sub_self]

/-- **A bridge galaxy straddles `a_H(0)` with dimensionless outer ratio `< 1` and inner ratio `> 1`.** -/
theorem bridge_galaxy_spans_scale {gOut gIn a : ℝ}
    (ha : 0 < a) (hOut : gOut < a) (hIn : a < gIn) :
    gOut / a < 1 ∧ 1 < gIn / a :=
  ⟨(div_lt_one ha).mpr hOut, (one_lt_div ha).mpr hIn⟩

/-- **The arithmetic mean of `n > 0` strictly positive paired differences is strictly positive.** -/
theorem paired_mean_pos_of_all_pos {n : ℕ} {f : ℕ → ℝ}
    (hn : 0 < n) (hf : ∀ i ∈ Finset.range n, 0 < f i) :
    0 < (∑ i ∈ Finset.range n, f i) / (n : ℝ) :=
  div_pos (Finset.sum_pos hf (Finset.nonempty_range_iff.mpr hn.ne')) (Nat.cast_pos.mpr hn)

end DimensionalUnification.Hangs.GalaxyRadialProfile

#print axioms DimensionalUnification.Hangs.GalaxyRadialProfile.within_galaxy_discrepancy_rises_outward
#print axioms DimensionalUnification.Hangs.GalaxyRadialProfile.within_galaxy_log_diff_pos
#print axioms DimensionalUnification.Hangs.GalaxyRadialProfile.universal_rar_zero_radial_tilt
#print axioms DimensionalUnification.Hangs.GalaxyRadialProfile.bridge_galaxy_spans_scale
#print axioms DimensionalUnification.Hangs.GalaxyRadialProfile.paired_mean_pos_of_all_pos
