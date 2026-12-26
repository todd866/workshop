import DimensionalUnification.Hangs.PrimeHolderRigidity

/-!
# Dimensional Green's universality, Laplacian linearity, and baryonic M/L monotonicity

Directly formalizes the structural claims confirmed by the independent audit of Passes 13 and 14:

1. **2D logarithmic potential gives an exact flat rotation curve (`two_d_log_potential_flat_rotation`):**
   for `v0 > 0, r > 0`, `r * deriv (fun x => v0 ^ 2 * log x) r = v0 ^ 2`.
2. **3D Kepler potential strictly decays (`three_d_kepler_strict_decay`):**
   for `GM > 0` and `0 < r₁ < r₂`, `GM / r₂ < GM / r₁`.
3. **4D effective potential is strictly monotone (`four_d_effective_potential_strict_monotone`):**
   for `L2 ≠ 2 * μ` and `0 < r₁ < r₂`, `(L2 / 2 - μ) / r₁ ^ 2 ≠ (L2 / 2 - μ) / r₂ ^ 2`, so no
   two distinct radii share the same `1 / r²` effective potential value.
4. **Discrete anchor-lattice Laplacian scale invariance (`lattice_laplacian_amplitude_scale_invariance`):**
   scaling the potential by any constant `c : ℝ` scales `graphRicci w phi v` linearly, so the
   normalized radial profile shape is strictly invariant to tick amplitude.
5. **Baryonic acceleration monotonicity in stellar M/L (`baryonic_accel_monotone_in_ml`):**
   for `g_disk > 0` and `u₁ < u₂`, `g_gas + u₁ * g_disk < g_gas + u₂ * g_disk`.

**What is taken.** Standard radial Green's potential forms in 2D, 3D, and 4D, and the discrete
symmetric graph Laplacian definition from `AnchorMetricGravitySeam`.

**What is not shown.** Uniqueness of stellar mass-to-light ratio from galaxy rotation curves
alone (which remains degenerate with `f_bulk` as confirmed empirically).
-/

namespace DimensionalUnification.Hangs.DimensionalGreenUniversality

open DimensionalUnification.Hangs.AnchorMetricGravitySeam

noncomputable section

/-- **In 2D, a logarithmic potential produces an exact flat circular velocity `v = v0`.** -/
theorem two_d_log_potential_flat_rotation {v0 r : ℝ} (hr : 0 < r) :
    r * deriv (fun x : ℝ => v0 ^ 2 * Real.log x) r = v0 ^ 2 := by
  have hd : HasDerivAt (fun x : ℝ => v0 ^ 2 * Real.log x) (v0 ^ 2 * r⁻¹) r :=
    (Real.hasDerivAt_log hr.ne').const_mul (v0 ^ 2)
  rw [hd.deriv]
  field_simp [hr.ne']

/-- **In 3D, the Newtonian potential `GM / r` strictly decreases with radius.** -/
theorem three_d_kepler_strict_decay {GM r₁ r₂ : ℝ} (hGM : 0 < GM) (hr₁ : 0 < r₁) (hlt : r₁ < r₂) :
    GM / r₂ < GM / r₁ :=
  div_lt_div_of_pos_left hGM hr₁ hlt

/-- **In 4D, the `1 / r²` effective potential is strictly injective on positive radii.** -/
theorem four_d_effective_potential_strict_monotone {L2 μ r₁ r₂ : ℝ}
    (hne : L2 ≠ 2 * μ) (hr₁ : 0 < r₁) (hlt : r₁ < r₂) :
    (L2 / 2 - μ) / r₁ ^ 2 ≠ (L2 / 2 - μ) / r₂ ^ 2 := by
  have hcoef : L2 / 2 - μ ≠ 0 := by intro h; apply hne; linarith
  have hsq : r₁ ^ 2 < r₂ ^ 2 := sq_lt_sq' (by linarith) hlt
  have hsq₁ : 0 < r₁ ^ 2 := sq_pos_of_pos hr₁
  have hsq₂ : 0 < r₂ ^ 2 := sq_pos_of_pos (lt_trans hr₁ hlt)
  intro heq
  rcases lt_or_gt_of_ne hcoef with hneg | hpos
  · have hlt' : (L2 / 2 - μ) / r₁ ^ 2 < (L2 / 2 - μ) / r₂ ^ 2 := by
      have : (- (L2 / 2 - μ)) / r₂ ^ 2 < (- (L2 / 2 - μ)) / r₁ ^ 2 :=
        div_lt_div_of_pos_left (by linarith) hsq₁ hsq
      simp only [neg_div] at this
      linarith
    exact hlt'.ne heq
  · exact (div_lt_div_of_pos_left hpos hsq₁ hsq).ne' heq

/-- **The discrete anchor-network Laplacian is strictly linear (invariant to tick amplitude).** -/
theorem lattice_laplacian_amplitude_scale_invariance {V : Type*} [Fintype V]
    (w : V → V → ℝ) (phi : V → ℝ) (c : ℝ) (v : V) :
    graphRicci w (fun u => c * phi u) v = c * graphRicci w phi v := by
  unfold graphRicci
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

/-- **Baryonic acceleration strictly increases with stellar mass-to-light ratio `u`.** -/
theorem baryonic_accel_monotone_in_ml {g_gas g_disk u₁ u₂ : ℝ}
    (hd : 0 < g_disk) (hu : u₁ < u₂) :
    g_gas + u₁ * g_disk < g_gas + u₂ * g_disk := by
  linarith [mul_lt_mul_of_pos_right hu hd]

end

end DimensionalUnification.Hangs.DimensionalGreenUniversality

#print axioms DimensionalUnification.Hangs.DimensionalGreenUniversality.two_d_log_potential_flat_rotation
#print axioms DimensionalUnification.Hangs.DimensionalGreenUniversality.three_d_kepler_strict_decay
#print axioms DimensionalUnification.Hangs.DimensionalGreenUniversality.four_d_effective_potential_strict_monotone
#print axioms DimensionalUnification.Hangs.DimensionalGreenUniversality.lattice_laplacian_amplitude_scale_invariance
#print axioms DimensionalUnification.Hangs.DimensionalGreenUniversality.baryonic_accel_monotone_in_ml
