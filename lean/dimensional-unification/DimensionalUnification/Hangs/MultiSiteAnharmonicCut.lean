import DimensionalUnification.Hangs.HysteresisProgramDepth

/-!
# Multi-site non-Gaussian interacting `λ φ⁴` lattice cuts

Extends `ExactAnharmonicCut` (two coupled oscillators) to multi-site periodic interacting
`λ φ⁴` chains (`N = 4, 6`) with separated non-Gaussian mutual information `I_λ(A : B)`:

1. **UV counterterm cancellation beyond Gaussianity (`nongaussian_mutual_info_uv_cancellation`):**
   whenever `S_λ(X) = c_λ · bdry(X) + fin(X)` with additive boundary across disjoint regions
   `bdry(A ∪ B) = bdry(A) + bdry(B)`, the interacting UV divergence cancels identically from
   `I_λ(A : B) = S_λ(A) + S_λ(B) - S_λ(A ∪ B)`.
2. **Multi-site Gaussian extremality sandwich (`multisite_gaussian_extremality_sandwich`):**
   for `S_hf ≤ S_exact ≤ S_gauss`, the two gaps sum to `S_gauss - S_hf`, both are nonnegative,
   and strict ordering forces strictly positive total gap.
3. **Interacting mutual information bounds (`interacting_mutual_info_bounds`):**
   subadditivity (`S_A + S_B ≥ S_AB`) and Araki–Lieb (`|S_A - S_B| ≤ S_AB`) confine
   `0 ≤ I_λ(A : B) ≤ 2 · min(S_A, S_B)`.
4. **Anharmonic mass renormalization monotonicity (`anharmonic_mass_renormalization_monotone`):**
   positive coupling `λ > 0` and positive self-energy shift `c > 0` strictly increase
   `m_eff²(λ) = m₀² + c λ` and strictly lower any strictly antitone entropy bound.
5. **Interacting modular least room (`anharmonic_modular_least_room`):**
   relative entropy positivity `D(ρ ‖ ρ_vac,λ) = (⟨K_λ⟩_ρ - ⟨K_λ⟩_vac) - (S(ρ) - S(ρ_vac,λ)) ≥ 0`
   and vanishing first-order variation `δD = 0` enforce exact interacting modular balance
   `δS = δ⟨K_λ⟩` for arbitrary coupling `λ ≥ 0`.

**What is taken.** Abstract real entropies, boundary areas, effective mass parameters, and
interacting modular expectations (paired with exact Lanczos diagonalization of `N = 4, 6`
periodic `λ φ⁴` chains in `rust/field-cut-area/src/multisite_phi4_ed.rs`).

**What is not shown.** Continuum interacting `λ φ⁴` renormalization in `d ≥ 2` or
non-perturbative algebraic Type III₁ Tomita–Takesaki modular operators.
-/

namespace DimensionalUnification.Hangs.MultiSiteAnharmonicCut

/-- **Non-Gaussian mutual information cancels arbitrary coupling-dependent UV boundary terms.** -/
theorem nongaussian_mutual_info_uv_cancellation
    {cLam bdryA bdryB bdryAB finA finB finAB sA sB sAB : ℝ}
    (hA : sA = cLam * bdryA + finA)
    (hB : sB = cLam * bdryB + finB)
    (hAB : sAB = cLam * bdryAB + finAB)
    (hadd : bdryAB = bdryA + bdryB) :
    sA + sB - sAB = finA + finB - finAB := by
  rw [hA, hB, hAB, hadd]
  ring

/-- **Multi-site Gaussian extremality sandwich (`S_hf ≤ S_exact ≤ S_gauss`).** -/
theorem multisite_gaussian_extremality_sandwich {sHf sExact sGauss : ℝ}
    (h1 : sHf ≤ sExact) (h2 : sExact ≤ sGauss) :
    (sExact - sHf) + (sGauss - sExact) = sGauss - sHf ∧
    0 ≤ sExact - sHf ∧
    0 ≤ sGauss - sExact ∧
    (sHf < sExact → sExact < sGauss → 0 < sGauss - sHf) := by
  refine ⟨by ring, by linarith, by linarith, fun hlt1 hlt2 => by linarith⟩

/-- **Subadditivity and Araki–Lieb bound non-Gaussian mutual information in `[0, 2 min(S_A, S_B)]`.** -/
theorem interacting_mutual_info_bounds {sA sB sAB : ℝ}
    (hsub : sAB ≤ sA + sB)
    (hal : |sA - sB| ≤ sAB) :
    0 ≤ sA + sB - sAB ∧ sA + sB - sAB ≤ 2 * min sA sB := by
  have h1 : sA - sB ≤ sAB := (abs_le.mp hal).2
  have h2 : sB - sA ≤ sAB := by linarith [(abs_le.mp hal).1]
  refine ⟨by linarith, ?_⟩
  rcases le_total sA sB with hab | hba
  · rw [min_eq_left hab]; linarith
  · rw [min_eq_right hba]; linarith

/-- **Repulsive quartic self-energy shift strictly raises `m_eff²` and lowers antitone entropy bounds.** -/
theorem anharmonic_mass_renormalization_monotone {m0Sq c lam : ℝ} (f : ℝ → ℝ)
    (hc : 0 < c) (hlam : 0 < lam) (hanti : StrictAnti f) :
    m0Sq < m0Sq + c * lam ∧ f (m0Sq + c * lam) < f m0Sq := by
  have hgt : m0Sq < m0Sq + c * lam := by nlinarith
  exact ⟨hgt, hanti hgt⟩

/-- **Interacting modular least room: `δD = 0` enforces `δS = δ⟨K_λ⟩` at any coupling `λ`.** -/
theorem anharmonic_modular_least_room {kRho kVac sRho sVac dRho : ℝ}
    (hD : dRho = (kRho - kVac) - (sRho - sVac))
    (hmin : dRho = 0) :
    sRho - sVac = kRho - kVac := by
  linarith

end DimensionalUnification.Hangs.MultiSiteAnharmonicCut

#print axioms DimensionalUnification.Hangs.MultiSiteAnharmonicCut.nongaussian_mutual_info_uv_cancellation
#print axioms DimensionalUnification.Hangs.MultiSiteAnharmonicCut.multisite_gaussian_extremality_sandwich
#print axioms DimensionalUnification.Hangs.MultiSiteAnharmonicCut.interacting_mutual_info_bounds
#print axioms DimensionalUnification.Hangs.MultiSiteAnharmonicCut.anharmonic_mass_renormalization_monotone
#print axioms DimensionalUnification.Hangs.MultiSiteAnharmonicCut.anharmonic_modular_least_room