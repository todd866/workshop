import DimensionalUnification.Hangs.MicrocanonicalBostConnes

/-!
# Exact non-Gaussian anharmonic field cuts and extremality bounds

Addresses Pass 29's open boundary (going beyond the Gaussian Hartree–Fock approximation)
for a coupled `λ φ⁴` two-oscillator system solved by exact diagonalization:

1. **Gaussian excess kurtosis vanishes (`gaussian_kurtosis_excess_zero`):**
   for `m2 > 0` and `m4 = 3 * m2 ^ 2`, `excessKurtosis m2 m4 = 0`.
2. **Repulsive quartic sub-Gaussianity (`subgaussian_kurtosis_neg`):**
   for `m2 > 0` and `m4 < 3 * m2 ^ 2`, `excessKurtosis m2 m4 < 0`.
3. **Schmidt purity bound (`schmidt_purity_le_one`):**
   for any finite Schmidt spectrum `p i ≥ 0` with `∑ p i = 1`, `∑ (p i) ^ 2 ≤ 1`.
4. **Gaussian extremality preserves entanglement caps (`nongaussian_extremality_preserves_cap`):**
   by Wolf–Giedke–Cirac extremality, `S_exact ≤ S_gauss`, so any cap on the Gaussian
   second-moment proxy bounds the exact non-Gaussian entanglement entropy.
5. **Positive spectral gap isolates ground state (`fock_ground_energy_gap_pos`):**
   a strictly positive gap `E0 < E1` with `E1 ≤ E k` for all excited states `k ≠ 0`
   guarantees `0 < E1 - E0` and strictly separates every excited state from the vacuum.

**What is taken.** Finite-dimensional real Schmidt weights `p i`, second/fourth moments
`(m2, m4)`, and the Gaussian extremality inequality `S_exact ≤ S_gauss` (verified
numerically in `rust/field-cut-area/src/exact_phi4_ed.rs`).

**What is not shown.** Continuum interacting `λ φ⁴` renormalization in `d ≥ 2` or
non-perturbative algebraic Type III₁ Tomita–Takesaki modular operators.
-/

namespace DimensionalUnification.Hangs.ExactAnharmonicCut

/-- Excess kurtosis of a symmetric zero-mean field mode from second and fourth moments. -/
noncomputable def excessKurtosis (m2 m4 : ℝ) : ℝ :=
  m4 / (3 * m2 ^ 2) - 1

/-- **Any Gaussian zero-mean mode (`m4 = 3 m2²`) has zero excess kurtosis.** -/
theorem gaussian_kurtosis_excess_zero {m2 m4 : ℝ} (hm2 : 0 < m2) (h : m4 = 3 * m2 ^ 2) :
    excessKurtosis m2 m4 = 0 := by
  unfold excessKurtosis
  have hden : 3 * m2 ^ 2 ≠ 0 := by positivity
  rw [h, div_self hden, sub_self]

/-- **Any sub-Gaussian mode (`m4 < 3 m2²`) has strictly negative excess kurtosis.** -/
theorem subgaussian_kurtosis_neg {m2 m4 : ℝ} (hm2 : 0 < m2) (h : m4 < 3 * m2 ^ 2) :
    excessKurtosis m2 m4 < 0 := by
  unfold excessKurtosis
  have hden : 0 < 3 * m2 ^ 2 := by positivity
  have hlt : m4 / (3 * m2 ^ 2) < 1 := by
    rw [div_lt_one hden]
    exact h
  linarith

/-- **Purity of any finite reduced density matrix spectrum is bounded above by `1`.** -/
theorem schmidt_purity_le_one {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ∑ i, p i ^ 2 ≤ 1 := by
  have hle1 : ∀ i, p i ≤ 1 := fun i => by
    have := Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
    linarith
  have hsq : ∀ i, p i ^ 2 ≤ p i := fun i => by
    have h1 := hle1 i
    have h0 := hp i
    nlinarith
  calc ∑ i, p i ^ 2 ≤ ∑ i, p i := Finset.sum_le_sum (fun i _ => hsq i)
    _ = 1 := hsum

/-- **Gaussian extremality (`S_exact ≤ S_gauss`) preserves any entanglement cap.** -/
theorem nongaussian_extremality_preserves_cap {sExact sGauss cap : ℝ}
    (hext : sExact ≤ sGauss) (hcap : sGauss ≤ cap) :
    sExact ≤ cap :=
  le_trans hext hcap

/-- **A positive Fock spectral gap strictly isolates the ground state from excitations.** -/
theorem fock_ground_energy_gap_pos {n : ℕ} (E : Fin (n + 2) → ℝ)
    (hgap : E 0 < E 1) (hord : ∀ k : Fin (n + 2), k ≠ 0 → E 1 ≤ E k) :
    0 < E 1 - E 0 ∧ ∀ k : Fin (n + 2), k ≠ 0 → E 0 < E k :=
  ⟨by linarith, fun k hk => lt_of_lt_of_le hgap (hord k hk)⟩

end DimensionalUnification.Hangs.ExactAnharmonicCut

#print axioms DimensionalUnification.Hangs.ExactAnharmonicCut.gaussian_kurtosis_excess_zero
#print axioms DimensionalUnification.Hangs.ExactAnharmonicCut.subgaussian_kurtosis_neg
#print axioms DimensionalUnification.Hangs.ExactAnharmonicCut.schmidt_purity_le_one
#print axioms DimensionalUnification.Hangs.ExactAnharmonicCut.nongaussian_extremality_preserves_cap
#print axioms DimensionalUnification.Hangs.ExactAnharmonicCut.fock_ground_energy_gap_pos
