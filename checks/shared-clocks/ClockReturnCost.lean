import Mathlib

/-! Cost of a record on a static future. All spectral integrals here use dk,
before inserting the physical radial factors. No field equations are assumed. -/
namespace ClockReturnCost
open MeasureTheory Real Filter Topology
noncomputable section

def gain (K k : ℝ) := K * k^2 * (log K - log k) - (K-k)*k^2

def rebate (K : ℝ) : ℝ → ℝ := (Set.Ioc 0 K).indicator (gain K)

def prim (K k : ℝ) := K/3 * k^3 * (log K - log k) - 2*K*k^3/9 + k^4/4

theorem gain_cont (K : ℝ) : Continuous (gain K) := by
  have eq : gain K = fun k => K*k^2*log K - K*k*(k*log k) - (K-k)*k^2 := by
    ext k
    unfold gain
    ring
  rw [eq]
  exact (((continuous_const.mul (continuous_id'.pow 2)).mul continuous_const).sub
    ((continuous_const.mul continuous_id').mul Real.continuous_mul_log)).sub
    ((continuous_const.sub continuous_id').mul (continuous_id'.pow 2))

theorem prim_cont (K : ℝ) : Continuous (prim K) := by
  have eq : prim K = fun k => k * gain K k / 3 + K*k^3/9 - k^4/12 := by
    ext k
    unfold prim gain
    ring
  rw [eq]
  have := gain_cont K
  fun_prop

theorem prim_deriv (K : ℝ) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (prim K) (gain K k) k := by
  have x := hasDerivAt_id' k
  have hg := ((((x.pow 3).const_mul (K/3)).mul
    ((Real.hasDerivAt_log hk.ne').const_sub (log K))).sub
    (((x.pow 3).const_mul (2*K)).div_const 9)).add ((x.pow 4).div_const 4)
  convert hg using 1
  · rfl
  unfold gain
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem rebate_int (K : ℝ) : IntegrableOn (rebate K) (Set.Ioi 0) := by
  have ig : IntegrableOn (gain K) (Set.Ioc 0 K) :=
    ((gain_cont K).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  exact (integrable_indicator_iff measurableSet_Ioc |>.mpr ig).integrableOn

theorem rebate_area {K : ℝ} (hK : 0 < K) :
    ∫ k in Set.Ioi (0:ℝ), rebate K k = K^4/36 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by
    intro k hk
    exact Set.indicator_of_notMem (fun h : k ∈ Set.Ioc 0 K => hk h.1) _ : ∀ k ∉ Set.Ioi (0:ℝ), rebate K k = 0)]
  unfold rebate
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hK.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hK.le (prim_cont K).continuousOn
      (fun k hk => prim_deriv K hk.1) ((gain_cont K).intervalIntegrable 0 K)]
  simp [prim]
  ring

theorem point {K k n : ℝ} (hK : 0 < K) (hk : 0 < k) (hn : 0 ≤ n) :
    K * (k^2 * log (1+n)) ≤ k^3*n + rebate K k := by
  have h : 0 < 1+n := by positivity
  rcases le_or_gt k K with hle | hgt
  · rw [rebate, Set.indicator_of_mem (show k ∈ Set.Ioc 0 K from ⟨hk,hle⟩)]
    have e := log_le_sub_one_of_pos (show 0 < k*(1+n)/K by positivity)
    rw [Real.log_div (by positivity) hK.ne', Real.log_mul hk.ne' h.ne'] at e
    have m := (le_div_iff₀ hK).mp (le_sub_iff_add_le.mp e)
    unfold gain
    linarith only [mul_le_mul_of_nonneg_left m (sq_nonneg k)]
  · rw [rebate, Set.indicator_of_notMem (show k ∉ Set.Ioc 0 K from fun h => hgt.not_ge h.2)]
    have e := log_le_sub_one_of_pos h
    linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ K*k^2 by positivity),
      mul_le_mul_of_nonneg_right hgt.le (show 0 ≤ k^2*n by positivity)]

theorem point_capped {K k n r : ℝ} (hK : 0 < K) (hk : 0 < k) (hn : 0 ≤ n)
    (hr : 0 < r) (hr1 : r ≤ 1) (cap : r*(1+n) ≤ 1) :
    K * (k^2 * log (1+n)) + r⁻¹ * rebate (K*r) k ≤ k^3*n + rebate K k := by
  rcases le_or_gt k (K*r) with hle | hgt
  · have leK : k ≤ K := hle.trans (mul_le_of_le_one_right hK.le hr1)
    rw [rebate, rebate, Set.indicator_of_mem (show k ∈ Set.Ioc 0 (K*r) from ⟨hk,hle⟩),
        Set.indicator_of_mem (show k ∈ Set.Ioc 0 K from ⟨hk,leK⟩)]
    have e := log_le_sub_one_of_pos (show 0 < r*(1+n) by positivity)
    rw [Real.log_mul hr.ne' (by positivity)] at e
    unfold gain
    rw [Real.log_mul hK.ne' hr.ne']
    apply (mul_le_mul_iff_right₀ hr).mp
    rw [mul_add, ← mul_assoc r r⁻¹, mul_inv_cancel₀ hr.ne', one_mul]
    linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ K*r*k^2 by positivity),
      mul_nonneg (sub_nonneg.mpr hle) (mul_nonneg (sq_nonneg k) (sub_nonneg.mpr cap))]
  · rw [rebate, Set.indicator_of_notMem (show k ∉ Set.Ioc 0 (K*r) from fun h => hgt.not_ge h.2),
      mul_zero, add_zero]
    exact point hK hk hn

def record (n : ℝ → ℝ) (k : ℝ) := k^2 * log (1 + n k)

def energy (n : ℝ → ℝ) (k : ℝ) := k^3 * n k

/-- Set r = 0 for the unrestricted bound, or r = 1/(1+N) for a cap N. -/
theorem spectral_bound {K r : ℝ} (hK : 0 < K) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    {n : ℝ → ℝ} (hn : ∀ k > 0, 0 ≤ n k) (hc : ∀ k > 0, r*(1+n k) ≤ 1)
    (hd : IntegrableOn (record n) (Set.Ioi 0))
    (he : IntegrableOn (energy n) (Set.Ioi 0)) :
    K * (∫ k in Set.Ioi 0, record n k) - K^4*(1-r^3)/36 ≤
      ∫ k in Set.Ioi 0, energy n k := by
  have h := integral_mono_ae
    ((hd.const_mul K).add ((rebate_int (K*r)).const_mul r⁻¹))
    (he.integrable.add (rebate_int K).integrable) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hp : 0 < k := hk
      change K * (k^2 * log (1+n k)) + r⁻¹ * rebate (K*r) k ≤ k^3*n k + rebate K k
      rcases hr.eq_or_lt with e | ht
      · subst r
        simpa using point hK hp (hn k hp)
      · exact point_capped hK hp (hn k hp) ht hr1 (hc k hp))
  simp only [Pi.add_apply] at h
  rw [integral_add (hd.const_mul K) ((rebate_int (K*r)).const_mul r⁻¹),
    integral_add he.integrable (rebate_int K).integrable, integral_const_mul,
    integral_const_mul, rebate_area hK] at h
  rcases hr.eq_or_lt with e | ht
  · subst r
    simp at h ⊢
    linarith only [h]
  · rw [rebate_area (mul_pos hK ht)] at h
    have e : r⁻¹ * ((K*r)^4/36) = K^4*r^3/36 := by field_simp
    rw [e] at h
    linarith only [h]

def D (n : ℝ → ℝ) := (∫ k in Set.Ioi 0, record n k) / (4*π^2)

def E (n : ℝ → ℝ) := (∫ k in Set.Ioi 0, energy n k) / (2*π^2)

theorem energy_floor {K r : ℝ} (hK : 0 < K) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    {n : ℝ → ℝ} (hn : ∀ k > 0, 0 ≤ n k) (hc : ∀ k > 0, r*(1+n k) ≤ 1)
    (hd : IntegrableOn (record n) (Set.Ioi 0))
    (he : IntegrableOn (energy n) (Set.Ioi 0))
    (scale : 36*π^2*D n = K^3*(1-r^3)) :
    K^4*(1-r^3)/(24*π^2) ≤ E n := by
  have h := spectral_bound hK hr hr1 hn hc hd he
  unfold D at scale
  unfold E
  field_simp at scale ⊢
  linarith only [h, congrArg (fun x : ℝ => K*x) scale]

/-- On the putative static future, the cosmological constant cancels out of
rho + p. The interference term has to decay and other matter satisfies NEC. -/
theorem no_flat_tail {ρ Λ : ℝ} (hρ : 0 < ρ) {c u p : ℝ → ℝ}
    (decay : Tendsto c atTop (𝓝 0)) (nec : ∀ᶠ t in atTop, 0 ≤ u t + p t)
    (density : ∀ᶠ t in atTop, ρ + u t + Λ = 0)
    (pressure : ∀ᶠ t in atTop, ρ/3 + c t + p t - Λ = 0) : False := by
  have lim : 0 ≤ -(4*ρ/3) := by
    apply le_of_tendsto decay
    filter_upwards [nec, density, pressure] with t h1 h2 h3
    linarith
  linarith

/-- Bound the accumulated record without solving a cubic for its scale. -/
theorem record_budget {K : ℝ} (hK : 0 < K)
    {n : ℝ → ℝ} (hn : ∀ k > 0, 0 ≤ n k)
    (hd : IntegrableOn (record n) (Set.Ioi 0))
    (he : IntegrableOn (energy n) (Set.Ioi 0)) :
    2*K*D n ≤ E n + K^4/(72*π^2) := by
  have h := spectral_bound hK le_rfl (by norm_num : (0:ℝ) ≤ 1) hn (by simp) hd he
  simp only [zero_pow (by decide : 3 ≠ 0), sub_zero, mul_one] at h
  unfold D E
  field_simp
  linarith only [h]

/-- If successive exits leave a fixed positive increment, their energy
densities cannot all stay below a common ceiling. The increment is an input. -/
theorem no_bounded_repeat {n : ℕ → ℝ → ℝ} {δ B : ℝ} (hδ : 0 < δ)
    (hn : ∀ i, ∀ k > 0, 0 ≤ n i k)
    (hd : ∀ i, IntegrableOn (record (n i)) (Set.Ioi 0))
    (he : ∀ i, IntegrableOn (energy (n i)) (Set.Ioi 0))
    (gain_each : ∀ i, i*δ ≤ D (n i)) (budget : ∀ i, E (n i) ≤ B) : False := by
  obtain ⟨i, hi⟩ := exists_nat_gt ((B + 1/(72*π^2))/(2*δ))
  have e := (div_lt_iff₀ (by positivity : 0 < 2*δ)).mp hi
  have h := record_budget (by norm_num : (0:ℝ) < 1) (hn i) (hd i) (he i)
  rw [one_pow] at h
  linarith only [h, e, budget i, gain_each i]

/-- Absolute values of successive transfer coefficients obey these two
triangle inequalities. There is no independence condition on the phases. -/
theorem transfer_step {x y a b w : ℝ} (hx : 0 ≤ x)
    (hb : 0 ≤ b) (hab : a ≤ 1 + b) (hw : y+x ≤ w) :
    a*x + b*y ≤ x + w*b := by
  linarith only [mul_le_mul_of_nonneg_right hab hx, mul_le_mul_of_nonneg_right hw hb]

/-- Scalar end of the argument for geometrically stretched pulses.
F measures the weighted L² size of the off-diagonal coefficient. -/
theorem stretched {F : ℕ → ℝ} {q C : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 ≤ C) (zero : F 0 = 0)
    (step : ∀ i, F (i+1) ≤ F i + C*q^i) (N : ℕ) :
    F N ≤ C/(1-q) := by
  have hp := sub_pos.mpr hq1
  have aux : ∀ i, F i * (1-q) ≤ C*(1-q^i) := by
    intro i
    induction i with
    | zero => simp [zero]
    | succ i ih =>
      rw [pow_succ]
      linarith only [ih, mul_le_mul_of_nonneg_right (step i) hp.le]
  apply (le_div_iff₀ hp).mpr
  linarith only [aux N, mul_nonneg hc (pow_nonneg hq N)]

end
end ClockReturnCost

#print axioms ClockReturnCost.gain_cont
#print axioms ClockReturnCost.prim_cont
#print axioms ClockReturnCost.prim_deriv
#print axioms ClockReturnCost.rebate_int
#print axioms ClockReturnCost.rebate_area
#print axioms ClockReturnCost.point
#print axioms ClockReturnCost.point_capped
#print axioms ClockReturnCost.spectral_bound
#print axioms ClockReturnCost.energy_floor
#print axioms ClockReturnCost.no_flat_tail
#print axioms ClockReturnCost.record_budget
#print axioms ClockReturnCost.no_bounded_repeat
#print axioms ClockReturnCost.transfer_step
#print axioms ClockReturnCost.stretched
