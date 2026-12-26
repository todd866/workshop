import DimensionalUnification.Hangs.ExactAnharmonicCut

/-!
# Matched-acceleration HSB vs. LSB invariance on the radial acceleration relation

Addresses Pass 27's regime-separation confound (`n_LSB = 0` above `g_bar / a_H(0) = 1.0`)
by restricting both high- and low-surface-brightness galaxies to identical acceleration
windows (`g_bar / a_H(0) < 0.30` and `0.03 ≤ g_bar / a_H(0) ≤ 0.30`):

1. **Acceleration-only universality (`matched_window_equal_acc_equal_mdar`):**
   if `D` depends solely on `g_bar / a_H`, equal `g_bar` forces identical `D` across
   arbitrary surface brightnesses `Σ_H ≠ Σ_L`.
2. **Lipschitz discrepancy bound inside a matched band (`matched_window_bounded_discrepancy`):**
   if `f` is `L`-Lipschitz on log-acceleration, two points inside `[x_lo, x_hi]` cannot
   differ by more than `L * (x_hi - x_lo)`.
3. **Positive matched band width (`matched_band_width_pos`):**
   for `0 < g_lo < g_hi`, `0 < Real.log g_hi - Real.log g_lo`.
4. **Positive scatter ratio (`variance_ratio_pos`):**
   for positive RMS scatters `σ_H > 0, σ_L > 0`, `0 < σ_H / σ_L`.
5. **Bootstrap CI zero-crossing characterization (`zero_in_ci_iff_endpoints`):**
   `0 ∈ [lo, hi] ↔ lo ≤ 0 ∧ 0 ≤ hi`.

**What is taken.** Abstract single-variable acceleration law `D(g_bar, Σ) = f(g_bar)` and
positive finite scatter estimates (tested on real SPARC data in
`rust/dm-landscape/src/sparc_matched_sb.rs`).

**What is not shown.** Microscopic derivation explaining why galaxies of vastly different
surface brightness share the same acceleration scale `a_H(0) = c H_0 / (2π)`.
-/

namespace DimensionalUnification.Hangs.MatchedAccelerationSplit

/-- **Under a pure acceleration law, surface brightness cannot split equal-`g_bar` points.** -/
theorem matched_window_equal_acc_equal_mdar {f : ℝ → ℝ} {gH gL _sigH _sigL : ℝ}
    (hg : gH = gL) :
    f gH = f gL := by
  rw [hg]

/-- **Within a matched log-acceleration band, discrepancy spread is bounded by `L * width`.** -/
theorem matched_window_bounded_discrepancy {f : ℝ → ℝ} {L xLo xHi xH xL : ℝ}
    (hL : 0 ≤ L)
    (hlip : ∀ a b, |f a - f b| ≤ L * |a - b|)
    (hH : xLo ≤ xH ∧ xH ≤ xHi) (hL' : xLo ≤ xL ∧ xL ≤ xHi) :
    |f xH - f xL| ≤ L * (xHi - xLo) := by
  have habs : |xH - xL| ≤ xHi - xLo := abs_le.mpr ⟨by linarith, by linarith⟩
  calc |f xH - f xL| ≤ L * |xH - xL| := hlip xH xL
    _ ≤ L * (xHi - xLo) := mul_le_mul_of_nonneg_left habs hL

/-- **Any non-degenerate matched acceleration band `0 < g_lo < g_hi` has positive log width.** -/
theorem matched_band_width_pos {gLo gHi : ℝ} (hlo : 0 < gLo) (hlt : gLo < gHi) :
    0 < Real.log gHi - Real.log gLo := by
  have hlog : Real.log gLo < Real.log gHi := Real.log_lt_log hlo hlt
  linarith

/-- **The HSB-to-LSB RMS scatter ratio is strictly positive when both scatters are positive.** -/
theorem variance_ratio_pos {rmsH rmsL : ℝ} (hH : 0 < rmsH) (hL : 0 < rmsL) :
    0 < rmsH / rmsL :=
  div_pos hH hL

/-- **A closed confidence interval `[lo, hi]` contains zero iff `lo ≤ 0 ∧ 0 ≤ hi`.** -/
theorem zero_in_ci_iff_endpoints {lo hi : ℝ} :
    (0 : ℝ) ∈ Set.Icc lo hi ↔ lo ≤ 0 ∧ 0 ≤ hi :=
  Set.mem_Icc

end DimensionalUnification.Hangs.MatchedAccelerationSplit

#print axioms DimensionalUnification.Hangs.MatchedAccelerationSplit.matched_window_equal_acc_equal_mdar
#print axioms DimensionalUnification.Hangs.MatchedAccelerationSplit.matched_window_bounded_discrepancy
#print axioms DimensionalUnification.Hangs.MatchedAccelerationSplit.matched_band_width_pos
#print axioms DimensionalUnification.Hangs.MatchedAccelerationSplit.variance_ratio_pos
#print axioms DimensionalUnification.Hangs.MatchedAccelerationSplit.zero_in_ci_iff_endpoints
