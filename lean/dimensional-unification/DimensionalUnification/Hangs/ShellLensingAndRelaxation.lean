import DimensionalUnification.Hangs.TransientDimensionAndPatches

/-!
# Projected horizon shells, BTFR dimension inversion, and orbital precession

Formalises the analytical properties tested numerically against the real 175-galaxy SPARC catalog,
full 2D Bullet Cluster convergence maps, and 512-patch 3D spatial halos in `rust/dm-landscape/`:

1. **BTFR slope to effective dimension (`btfr_slope_to_dimension_inv`):**
   `dimFromBtfr β = 1 / (2 β)` maps `β = 1/4` to `D = 2`, maps `β = 1/6` to `D = 3`, and decreases
   strictly with `β > 0`.
2. **Projected horizon shell positivity and monotonicity (`projected_shell_positive_and_monotone`):**
   `sigmaShell Σ₀ rc r = Σ₀ / √(r² + rc²)` stays strictly positive, is bounded above by the finite
   soft core `Σ₀ / rc`, and falls strictly for `r ≥ 0`.
3. **Projected shell axisymmetry (`projected_shell_axisymmetric`):**
   replacing `(x, y)` by `(y, x)` or `(-x, y)` leaves `sigmaShell Σ₀ rc (√(x² + y²))` invariant.
4. **Differential orbital precession (`orbital_precession_rate_monotone`):**
   for flat rotation velocity `vc > 0`, `omegaOrb vc r = vc / r` decreases strictly with radius,
   creating stronger alignment disruption in inner halos than in outer halos.
5. **Two-component aperture lensing ratio (`two_component_aperture_mass_exceeds_baryon`):**
   for positive baryonic mass `M_b` and nonnegative shell/bulk excesses with `M_shell + M_bulk > 0`,
   total aperture mass strictly exceeds `M_b` and achieves ratio `R` iff `(M_shell + M_bulk) / M_b = R - 1`.

**What is taken.** Idealised cored projected shell profile, flat rotation curve precession rate,
and linear aperture mass decomposition.

**What is not shown.** First-principles derivation of `a_shell` or the exact galaxy-by-galaxy
merger history fixing morphological scatter in real SPARC galaxies.
-/

namespace DimensionalUnification.Hangs.ShellLensingAndRelaxation

noncomputable section

/-- Effective dimension inferred from the Baryonic Tully-Fisher slope `β = d log V / d log M_b`. -/
def dimFromBtfr (β : ℝ) : ℝ := 1 / (2 * β)

/-- **BTFR slope `1/4` corresponds to `D = 2`, `1/6` to `D = 3`, decreasing strictly with `β`.** -/
theorem btfr_slope_to_dimension_inv :
    dimFromBtfr (1 / 4) = 2 ∧
    dimFromBtfr (1 / 6) = 3 ∧
    (∀ β₁ β₂ : ℝ, 0 < β₁ → β₁ < β₂ → dimFromBtfr β₂ < dimFromBtfr β₁) := by
  refine ⟨by norm_num [dimFromBtfr], by norm_num [dimFromBtfr], ?_⟩
  intro β₁ β₂ h1 h12
  unfold dimFromBtfr
  have h2pos : 0 < 2 * β₁ := by linarith
  have h2lt : 2 * β₁ < 2 * β₂ := by linarith
  exact one_div_lt_one_div_of_lt h2pos h2lt

/-- Soft-cored projected 2D horizon-shell surface density `Σ₀ / √(r² + rc²)`. -/
def sigmaShell (sig0 rc r : ℝ) : ℝ := sig0 / Real.sqrt (r ^ 2 + rc ^ 2)

/-- **Projected horizon shell is strictly positive, cored at `sig0 / rc`, and strictly decreasing.** -/
theorem projected_shell_positive_and_monotone {sig0 rc : ℝ} (hSig : 0 < sig0) (hrc : 0 < rc) :
    (∀ r : ℝ, 0 < sigmaShell sig0 rc r ∧ sigmaShell sig0 rc r ≤ sig0 / rc) ∧
    (∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ < r₂ → sigmaShell sig0 rc r₂ < sigmaShell sig0 rc r₁) := by
  constructor
  · intro r
    unfold sigmaShell
    have hrad : 0 < r ^ 2 + rc ^ 2 := by positivity
    have hsq_pos : 0 < Real.sqrt (r ^ 2 + rc ^ 2) := Real.sqrt_pos.mpr hrad
    have hrc_le : rc ≤ Real.sqrt (r ^ 2 + rc ^ 2) := by
      calc rc = Real.sqrt (rc ^ 2) := (Real.sqrt_sq hrc.le).symm
        _ ≤ Real.sqrt (r ^ 2 + rc ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    exact ⟨div_pos hSig hsq_pos, div_le_div_of_nonneg_left hSig.le hrc hrc_le⟩
  · intro r₁ r₂ h1 h12
    unfold sigmaShell
    have hrad1 : 0 < r₁ ^ 2 + rc ^ 2 := by positivity
    have hrad_lt : r₁ ^ 2 + rc ^ 2 < r₂ ^ 2 + rc ^ 2 := by nlinarith
    have hsq1 : 0 < Real.sqrt (r₁ ^ 2 + rc ^ 2) := Real.sqrt_pos.mpr hrad1
    have hsq_lt : Real.sqrt (r₁ ^ 2 + rc ^ 2) < Real.sqrt (r₂ ^ 2 + rc ^ 2) :=
      Real.sqrt_lt_sqrt hrad1.le hrad_lt
    exact div_lt_div_of_pos_left hSig hsq1 hsq_lt

/-- **Projected horizon shell is axisymmetric and reflection-invariant (zero ellipticity).** -/
theorem projected_shell_axisymmetric (sig0 rc x y : ℝ) :
    sigmaShell sig0 rc (Real.sqrt (x ^ 2 + y ^ 2)) =
      sigmaShell sig0 rc (Real.sqrt (y ^ 2 + x ^ 2)) ∧
    sigmaShell sig0 rc (Real.sqrt ((-x) ^ 2 + y ^ 2)) =
      sigmaShell sig0 rc (Real.sqrt (x ^ 2 + y ^ 2)) := by
  constructor
  · unfold sigmaShell
    rw [add_comm (x ^ 2) (y ^ 2)]
  · unfold sigmaShell
    rw [neg_sq]

/-- Flat-rotation-curve orbital precession frequency `Ω(r) = vc / r`. -/
def omegaOrb (vc r : ℝ) : ℝ := vc / r

/-- **Orbital precession frequency decreases strictly with galactocentric radius.** -/
theorem orbital_precession_rate_monotone {vc : ℝ} (hv : 0 < vc) :
    ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → omegaOrb vc r₂ < omegaOrb vc r₁ := by
  intro r₁ r₂ h1 h12
  unfold omegaOrb
  exact div_lt_div_of_pos_left hv h1 h12

/-- **Two-component aperture mass strictly exceeds baryon mass and fixes the lensing ratio.** -/
theorem two_component_aperture_mass_exceeds_baryon {M_b M_shell M_bulk : ℝ}
    (hb : 0 < M_b) (_hs : 0 ≤ M_shell) (_hk : 0 ≤ M_bulk) (hpos : 0 < M_shell + M_bulk) :
    M_b < M_b + M_shell + M_bulk ∧
    (M_b + M_shell + M_bulk) / M_b = 1 + (M_shell + M_bulk) / M_b ∧
    (∀ R : ℝ, (M_b + M_shell + M_bulk) / M_b = R ↔ (M_shell + M_bulk) / M_b = R - 1) := by
  have _ : 0 ≤ M_shell + M_bulk := by linarith
  have heq : (M_b + M_shell + M_bulk) / M_b = 1 + (M_shell + M_bulk) / M_b := by
    field_simp [hb.ne']
    ring
  refine ⟨by linarith, heq, ?_⟩
  intro R
  rw [heq]
  constructor <;> intro h <;> linarith

end

end DimensionalUnification.Hangs.ShellLensingAndRelaxation

#print axioms DimensionalUnification.Hangs.ShellLensingAndRelaxation.btfr_slope_to_dimension_inv
#print axioms DimensionalUnification.Hangs.ShellLensingAndRelaxation.projected_shell_positive_and_monotone
#print axioms DimensionalUnification.Hangs.ShellLensingAndRelaxation.projected_shell_axisymmetric
#print axioms DimensionalUnification.Hangs.ShellLensingAndRelaxation.orbital_precession_rate_monotone
#print axioms DimensionalUnification.Hangs.ShellLensingAndRelaxation.two_component_aperture_mass_exceeds_baryon
