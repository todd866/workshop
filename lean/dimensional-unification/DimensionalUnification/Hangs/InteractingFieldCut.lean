import DimensionalUnification.Hangs.SurfaceBrightnessRAR

/-!
# Interacting (`λ φ⁴`) Hartree–Fock field cuts and area-law persistence

Advances Roadmap Win #1 (`Cut`) beyond free quadratic scalars by formalizing the monotone
structure of the Gaussian variational (Hartree–Fock) self-consistent gap equation for a
repulsive `λ φ⁴` scalar field.

1. **Hartree–Fock mass gap grows strictly with coupling (`hartree_mass_sq_strict_mono`):**
   for `v > 0` and `λ₁ < λ₂`, `m₀² + (λ₁ / 2) * v < m₀² + (λ₂ / 2) * v`.
2. **Effective correlation length shrinks strictly with mass (`effective_corr_len_decreases`):**
   for `0 < m₁ < m₂`, `1 / m₂ < 1 / m₁`.
3. **Quartic variational energy strictly exceeds free energy
   (`quartic_variational_energy_exceeds_free`):**
   for `λ > 0` and `v > 0`, `eFree < eFree + (λ / 8) * v²`.
4. **Damped fixed-point iteration preserves positivity
   (`damped_fixed_point_preserves_pos`):**
   for `x, y > 0` and `0 < α < 1`, `0 < (1 - α) * x + α * y`.
5. **Interacting entanglement stays under the horizon area bound
   (`interacting_area_bound_preserved`):**
   if `sInt ≤ sFree` and `sFree ≤ η * area`, then `sInt ≤ η * area`.

**What is taken.** Gaussian variational (Hartree–Fock) decoupling `⟨φ⁴⟩ = 3 ⟨φ²⟩²`, giving
effective mass shift `(λ / 2) ⟨φ²⟩` and energy shift `(λ / 8) ⟨φ²⟩²`.

**What is not shown.** Non-Gaussian connected 4-point cumulants, critical-point anomalous
dimensions, or full interacting Type III₁ algebraic QFT.
-/

namespace DimensionalUnification.Hangs.InteractingFieldCut

/-- **Increasing repulsive quartic coupling `λ` strictly raises the Hartree–Fock mass-squared.** -/
theorem hartree_mass_sq_strict_mono {m0 lam1 lam2 v : ℝ}
    (hv : 0 < v) (hlt : lam1 < lam2) :
    m0 ^ 2 + (lam1 / 2) * v < m0 ^ 2 + (lam2 / 2) * v := by
  nlinarith

/-- **A larger effective mass gap strictly shrinks the correlation length `ξ = 1 / m`.** -/
theorem effective_corr_len_decreases {m1 m2 : ℝ} (hm1 : 0 < m1) (hlt : m1 < m2) :
    1 / m2 < 1 / m1 :=
  one_div_lt_one_div_of_lt hm1 hlt

/-- **The repulsive quartic expectation `(λ / 8) v²` strictly raises variational energy.** -/
theorem quartic_variational_energy_exceeds_free {eFree lam v : ℝ}
    (hlam : 0 < lam) (hv : 0 < v) :
    eFree < eFree + (lam / 8) * v ^ 2 := by
  have hpos : 0 < (lam / 8) * v ^ 2 := by positivity
  linarith

/-- **A damped fixed-point update with `0 < α < 1` keeps positive variances strictly positive.** -/
theorem damped_fixed_point_preserves_pos {x y alpha : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ha0 : 0 < alpha) (ha1 : alpha < 1) :
    0 < (1 - alpha) * x + alpha * y := by
  nlinarith

/-- **Entropy suppression from repulsive coupling preserves any free-field area-law upper bound.** -/
theorem interacting_area_bound_preserved {sInt sFree eta area : ℝ}
    (hdrop : sInt ≤ sFree) (hfree : sFree ≤ eta * area) :
    sInt ≤ eta * area :=
  le_trans hdrop hfree

end DimensionalUnification.Hangs.InteractingFieldCut

#print axioms DimensionalUnification.Hangs.InteractingFieldCut.hartree_mass_sq_strict_mono
#print axioms DimensionalUnification.Hangs.InteractingFieldCut.effective_corr_len_decreases
#print axioms DimensionalUnification.Hangs.InteractingFieldCut.quartic_variational_energy_exceeds_free
#print axioms DimensionalUnification.Hangs.InteractingFieldCut.damped_fixed_point_preserves_pos
#print axioms DimensionalUnification.Hangs.InteractingFieldCut.interacting_area_bound_preserved
