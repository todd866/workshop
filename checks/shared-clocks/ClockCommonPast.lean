import Mathlib

/-! Candidate common broadcasts in a specified expanding patch.
The geometry is an input. Hubble units are used for the excess age. -/
namespace ClockCommonPast
noncomputable section
open Real MeasureTheory

/-- An expanding Euclidean front centred at p covers the entire ball
iff it reaches the centre by the radius-shifted deadline. -/
theorem covers {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (p : E) {R t : ℝ} (h : 0 ≤ R) :
    (∀ x : E, ‖x‖ ≤ R → ‖p-x‖ ≤ t) ↔ ‖p‖ ≤ t-R := by
  constructor
  · intro all
    by_cases hp : p = 0
    · obtain ⟨v, hv⟩ := exists_ne (0:E)
      have vp : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have eq : ‖(R/‖v‖) • v‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ vp.ne']
      have e := all _ eq.le
      rw [hp, zero_sub, norm_neg, eq] at e
      simp [hp, e]
    · have pp : 0 < ‖p‖ := norm_pos_iff.mpr hp
      have eq : ‖-((R/‖p‖) • p)‖ = R := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          div_mul_cancel₀ _ pp.ne']
      have e := all _ eq.le
      have add : p + (R/‖p‖) • p = (1+R/‖p‖) • p := by rw [add_smul, one_smul]
      rw [sub_neg_eq_add, add, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), add_mul, one_mul, div_mul_cancel₀ _ pp.ne'] at e
      linarith
  · intro hp x hx
    exact (norm_sub_le p x).trans (by linarith)

/-- The shift of the apex removes the radius from the intensity. -/
theorem size_cancel {b R y : ℝ} (hb : 0 < b) (hR : 0 ≤ R) :
    let w := (b+R)*exp y
    (w-b-R)^3 / w^4 * w = (1-exp (-y))^3 := by
  dsimp only
  rw [exp_neg]
  have hp : 0 < b+R := by positivity
  field_simp
  ring

def hazard (u : ℝ) :=
  u - 11/6 + 3*exp (-u) - 3/2*exp (-2*u) + 1/3*exp (-3*u)

theorem hazard_eq (u : ℝ) :
    (∫ v in (0:ℝ)..u, (1-exp (-v))^3) = hazard u := by
  have der (x : ℝ) : HasDerivAt hazard ((1-exp (-x))^3) x := by
    unfold hazard
    have d := hasDerivAt_id' x
    convert (((((d.sub_const (11/6)).add (d.neg.exp.const_mul 3)).sub
      ((d.const_mul (-2)).exp.const_mul (3/2))).add
      ((d.const_mul (-3)).exp.const_mul (1/3)))) using 1
    rw [show -2*x = -x + -x by ring, show -3*x = -x + -x + -x by ring]
    simp only [exp_add, Pi.neg_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have he : hazard 0 = 0 := by norm_num [hazard]
  rw [he,sub_zero]

theorem hazard_bounds {u : ℝ} (hu : 0 ≤ u) : u - 11/6 ≤ hazard u ∧ hazard u ≤ u := by
  constructor
  · unfold hazard
    have e := exp_le_exp.mpr (show -2*u ≤ -u by linarith)
    linarith [exp_pos (-u), exp_pos (-3*u)]
  · rw [← hazard_eq]
    calc
      _ ≤ ∫ _ in (0:ℝ)..u, (1:ℝ) := by
        apply intervalIntegral.integral_mono_on hu (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
        intro x hx
        have hp : 0 ≤ 1-exp (-x) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith [hx.1]))
        simpa using pow_le_pow_left₀ hp (show 1-exp (-x) ≤ 1 by linarith [exp_pos (-x)]) 3
      _ = u := by simp

def survival (k u : ℝ) := exp (-k * hazard u)

theorem tail {k u : ℝ} (hk : 0 < k) (hu : 0 ≤ u) :
    exp (-k*u) ≤ survival k u ∧ survival k u ≤ exp (11*k/6) * exp (-k*u) := by
  unfold survival
  rw [← exp_add]
  exact ⟨exp_le_exp.mpr (by nlinarith [(hazard_bounds hu).2]),
    exp_le_exp.mpr (by nlinarith [(hazard_bounds hu).1])⟩

theorem quantile {k u q : ℝ} (hk : 0 < k) (hu : 0 ≤ u) (he : survival k u = q) :
    -log q / k ≤ u ∧ u ≤ -log q / k + 11/6 := by
  rw [← he, survival, log_exp, neg_mul, neg_neg, mul_div_cancel_left₀ _ hk.ne']
  exact ⟨(hazard_bounds hu).2, by linarith [(hazard_bounds hu).1]⟩

/-- The exponential moment threshold in discrete tail form. The continuous
layer-cake test follows by comparison on each unit interval. -/
theorem tail_moment {k a : ℝ} (hk : 0 < k) :
    Summable (fun n : ℕ => exp (a*n) * survival k n) ↔ a < k := by
  have ratio : Summable (fun n : ℕ => exp (a*n) * exp (-k*(n:ℝ))) ↔ a < k := by
    have form (n : ℕ) : exp (a*n) * exp (-k*(n:ℝ)) = exp (a-k)^n := by
      rw [← exp_add, ← exp_nat_mul]
      congr 1
      ring
    simp only [form, summable_geometric_iff_norm_lt_one, Real.norm_eq_abs,
      abs_of_pos (exp_pos _), exp_lt_one_iff, sub_neg]
  constructor
  · intro h
    apply ratio.mp
    apply Summable.of_nonneg_of_le (fun n => by positivity) _ h
    intro n
    exact mul_le_mul_of_nonneg_left (tail hk (Nat.cast_nonneg n)).1 (exp_pos _).le
  · intro h
    apply Summable.of_nonneg_of_le (fun n => by unfold survival; positivity) _
      ((ratio.mpr h).mul_left (exp (11*k/6)))
    intro n
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (tail hk (Nat.cast_nonneg n)).2 (exp_pos _).le

/-- The old part of the common recording window. We subtract only finite
integrals and take the limit after subtraction. -/
def cost (z : ℝ) := z + z^2/2 + z^3/3
def front (z u : ℝ) := 1-(1-z)*exp (-u)

theorem cost_zero (u : ℝ) : hazard u = u - cost (front 0 u) := by
  unfold hazard cost front
  rw [show -2*u = -u + -u by ring, show -3*u = -u + -u + -u by ring]
  simp only [exp_add]
  ring

theorem front_mass (z u : ℝ) :
    (∫ v in (0:ℝ)..u, (front z v)^3) = u - cost (front z u) + cost z := by
  have der (x : ℝ) : HasDerivAt (fun v => v - cost (front z v)) ((front z x)^3) x := by
    have d := hasDerivAt_id' x
    have dw := (d.neg.exp.const_mul (1-z)).const_sub 1
    unfold front cost
    convert d.sub ((dw.add ((dw.pow 2).div_const 2)).add ((dw.pow 3).div_const 3)) using 1
    simp only [Pi.neg_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x)
    (Continuous.intervalIntegrable (by unfold front; fun_prop) _ _)]
  simp [front]

open Filter Topology

theorem retained (u d : ℝ) :
    let z := front 0 u
    let m := min d z
    Tendsto (fun t => hazard u +
      (∫ v in (0:ℝ)..t, (front z v)^3 - (front m v)^3)) atTop
      (𝓝 (u-cost m)) := by
  intro z m
  have c (w : ℝ) : Tendsto (fun t => cost (front w t)) atTop (𝓝 (cost 1)) := by
    have e : Tendsto (fun t => front w t) atTop (𝓝 1) := by
      simpa [front] using (tendsto_exp_neg_atTop_nhds_zero.const_mul (1-w)).const_sub (1:ℝ)
    exact (show Continuous cost by unfold cost; fun_prop).continuousAt.tendsto.comp e
  have eq (t : ℝ) : hazard u + (∫ v in (0:ℝ)..t, (front z v)^3 - (front m v)^3) =
      u-cost m + (cost (front m t) - cost (front z t)) := by
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by unfold front; fun_prop) _ _)
      (Continuous.intervalIntegrable (by unfold front; fun_prop) _ _),front_mass,front_mass,cost_zero]
    unfold z
    ring
  simp_rw [eq]
  simpa using ((c m).sub (c z)).const_add (u-cost m)

theorem gate_bound {u d : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d) :
    let mass := u-cost (min d (front 0 u))
    hazard u ≤ mass ∧ mass ≤ u := by
  have z : 0 ≤ front 0 u := by
    simp [front, exp_le_one_iff, hu]
  have m := le_min hd z
  have mono : cost (min d (front 0 u)) ≤ cost (front 0 u) := by
    have h := min_le_right d (front 0 u)
    unfold cost
    gcongr
  rw [cost_zero]
  exact ⟨sub_le_sub_left mono u, sub_le_self _ (by unfold cost; positivity)⟩

theorem hazard_strict {u : ℝ} (hu : 0 < u) : 0 < hazard u := by
  rw [← hazard_eq]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_ hu
  intro x hx
  exact pow_pos (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith [hx.1]))) _

theorem successive_windows {k u d : ℝ} (hk : 0 < k) (hu : 0 < u) (hd : 0 ≤ d) :
    let mass := u-cost (min d (front 0 u))
    Tendsto (fun n : ℕ => (exp (-k * mass))^n) atTop (𝓝 0) := by
  intro mass
  have hm : 0 < mass := (hazard_strict hu).trans_le (gate_bound hu.le hd).1
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hk) hm))

theorem time_limit {size duration s : ℝ} (hs : 0 < size) (hd : 0 < duration) :
    size*exp s < exp duration-1 ↔ s < log ((exp duration-1)/size) := by
  rw [lt_log_iff_exp_lt (div_pos (sub_pos.mpr (one_lt_exp_iff.mpr hd)) hs),lt_div_iff₀ hs,mul_comm]

end
end ClockCommonPast

#print axioms ClockCommonPast.covers
#print axioms ClockCommonPast.size_cancel
#print axioms ClockCommonPast.hazard_eq
#print axioms ClockCommonPast.hazard_bounds
#print axioms ClockCommonPast.tail
#print axioms ClockCommonPast.quantile
#print axioms ClockCommonPast.tail_moment
#print axioms ClockCommonPast.cost_zero
#print axioms ClockCommonPast.front_mass
#print axioms ClockCommonPast.retained
#print axioms ClockCommonPast.gate_bound
#print axioms ClockCommonPast.hazard_strict
#print axioms ClockCommonPast.successive_windows
#print axioms ClockCommonPast.time_limit
