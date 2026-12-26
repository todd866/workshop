import DimensionalUnification.Hangs.RadialAccelerationAndSeam

/-!
# Anchor-network ticks, link-metric entanglement deficit, and the 9/4ths seam

Closes the main seam between `dimensional-unification` (`S5` `LocalAnchorNetwork`, `S10` horizon
area shift) and `todd866/nine-fourths` (discrete graph Ricci curvature & `n^(9/4)` record scaling):

1. **Site area shift monotonicity (`site_area_shift_monotone_and_zero_at_hold`):**
   `deltaArea hbar G b k = 4 * log 2 * hbar * G * b * k` vanishes identically for silent reversible
   holds (`k = 0`) and grows strictly with tick count `k`.
2. **Small-ball entanglement deficit binds network area (`small_ball_deficit_binds_network_area`):**
   setting `kappa = 4 * log 2 * hbar * G * b` matches per-site and total summed entanglement
   deficit identically to the local horizon area shift across any finite site type `V`.
3. **Symmetric graph Laplacian conservation (`symmetric_graph_laplacian_conservation`):**
   for any symmetric link weight matrix `w u v = w v u` and any potential `phi : V → ℝ`, the
   discrete graph-Ricci flux `∑ v, ∑ u, w v u * (phi u - phi v)` vanishes identically.
4. **Differential ticks induce positive flux (`differential_ticks_induce_positive_flux`):**
   between any two linked sites with `k₁ < k₂` and `w_vu > 0`, the area-shift gradient drives a
   strictly positive flux.
5. **The `9/4` record sits strictly between area and volume (`nine_fourths_record_between_area_and_volume`):**
   for every scale `n > 1`, `n^2 < n^(9/4) < n^3`.

**What is taken.** Bekenstein-Jacobson per-bit area coefficient `4 log 2 * hbar * G * b` (`S10`)
and discrete symmetric graph Laplacian form.

**What is not shown.** Continuum Gromov-Hausdorff convergence of finite anchor lattices to smooth
Lorentzian manifolds.
-/

namespace DimensionalUnification.Hangs.AnchorMetricGravitySeam

noncomputable section

/-- Local horizon area shift per site after `k` irreversible anchor ticks (`S10`). -/
def deltaArea (hbar G b : ℝ) (k : ℕ) : ℝ := 4 * Real.log 2 * hbar * G * b * (k : ℝ)

/-- Small-ball entanglement deficit associated with `k` local ticks. -/
def entDeficit (kappa : ℝ) (k : ℕ) : ℝ := kappa * (k : ℝ)

/-- Discrete graph-Ricci Laplacian flux at vertex `v`. -/
def graphRicci {V : Type*} [Fintype V] (w : V → V → ℝ) (phi : V → ℝ) (v : V) : ℝ :=
  ∑ u : V, w v u * (phi u - phi v)

/-- **Local horizon area shift vanishes at silent holds and grows strictly with tick count.** -/
theorem site_area_shift_monotone_and_zero_at_hold {hbar G b : ℝ}
    (hh : 0 < hbar) (hG : 0 < G) (hb : 0 < b) :
    deltaArea hbar G b 0 = 0 ∧
    (∀ k₁ k₂ : ℕ, deltaArea hbar G b k₁ < deltaArea hbar G b k₂ ↔ k₁ < k₂) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoef : 0 < 4 * Real.log 2 * hbar * G * b := by positivity
  refine ⟨by simp [deltaArea], ?_⟩
  intro k₁ k₂
  unfold deltaArea
  constructor
  · intro h
    have hlt : (k₁ : ℝ) < (k₂ : ℝ) := lt_of_mul_lt_mul_left h hcoef.le
    exact_mod_cast hlt
  · intro h
    have hlt : (k₁ : ℝ) < (k₂ : ℝ) := by exact_mod_cast h
    exact mul_lt_mul_of_pos_left hlt hcoef

/-- **Small-ball entanglement deficit binds per-site and total anchor-network area shifts.** -/
theorem small_ball_deficit_binds_network_area {V : Type*} [Fintype V]
    (hbar G b : ℝ) (ticks : V → ℕ) :
    let kappa := 4 * Real.log 2 * hbar * G * b
    (∀ v : V, entDeficit kappa (ticks v) = deltaArea hbar G b (ticks v)) ∧
    (∑ v : V, entDeficit kappa (ticks v) = ∑ v : V, deltaArea hbar G b (ticks v)) := by
  intro kappa
  have hpt : ∀ v : V, entDeficit kappa (ticks v) = deltaArea hbar G b (ticks v) := by
    intro v
    simp [entDeficit, deltaArea, kappa]
  exact ⟨hpt, Finset.sum_congr rfl fun v _ => hpt v⟩

/-- **Symmetric link weights guarantee exact total graph-Ricci flux conservation.** -/
theorem symmetric_graph_laplacian_conservation {V : Type*} [Fintype V]
    (w : V → V → ℝ) (hsym : ∀ u v : V, w u v = w v u) (phi : V → ℝ) :
    ∑ v : V, graphRicci w phi v = 0 := by
  unfold graphRicci
  have hsplit : ∀ v : V,
      ∑ u : V, w v u * (phi u - phi v) =
        (∑ u : V, w v u * phi u) - ∑ u : V, w v u * phi v := by
    intro v
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib]
  have heq : (∑ v : V, ∑ u : V, w v u * phi u) = ∑ v : V, ∑ u : V, w v u * phi v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [hsym v u]
  linarith

/-- **Differential ticking between linked sites induces a strictly positive flux.** -/
theorem differential_ticks_induce_positive_flux {hbar G b w_vu : ℝ} {k₁ k₂ : ℕ}
    (hh : 0 < hbar) (hG : 0 < G) (hb : 0 < b) (hw : 0 < w_vu) (hk : k₁ < k₂) :
    0 < w_vu * (deltaArea hbar G b k₂ - deltaArea hbar G b k₁) := by
  have hlt := (site_area_shift_monotone_and_zero_at_hold hh hG hb).2 k₁ k₂ |>.mpr hk
  exact mul_pos hw (sub_pos.mpr hlt)

/-- **The `9/4` record capacity lies strictly between area (`n²`) and volume (`n³`).** -/
theorem nine_fourths_record_between_area_and_volume {n : ℝ} (hn : 1 < n) :
    n ^ (2 : ℝ) < n ^ ((9 : ℝ) / 4) ∧ n ^ ((9 : ℝ) / 4) < n ^ (3 : ℝ) := by
  constructor
  · exact Real.rpow_lt_rpow_of_exponent_lt hn (by norm_num)
  · exact Real.rpow_lt_rpow_of_exponent_lt hn (by norm_num)

end

end DimensionalUnification.Hangs.AnchorMetricGravitySeam

#print axioms DimensionalUnification.Hangs.AnchorMetricGravitySeam.site_area_shift_monotone_and_zero_at_hold
#print axioms DimensionalUnification.Hangs.AnchorMetricGravitySeam.small_ball_deficit_binds_network_area
#print axioms DimensionalUnification.Hangs.AnchorMetricGravitySeam.symmetric_graph_laplacian_conservation
#print axioms DimensionalUnification.Hangs.AnchorMetricGravitySeam.differential_ticks_induce_positive_flux
#print axioms DimensionalUnification.Hangs.AnchorMetricGravitySeam.nine_fourths_record_between_area_and_volume
