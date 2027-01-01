import Mathlib

/-! CLOCK_DILATION.md. Hilbert space consequences and scalar bounds.
The differential equation, scattering construction, spectral projections
and oscillatory integral estimates are supplied in the accompanying note. -/
namespace ClockDilation
open Filter Topology
noncomputable section
open scoped InnerProductSpace

section Records

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem cross_bound {a b : H} {O P : H →L[ℂ] H}
    (hO : ‖O‖ ≤ 1)
    (hs : ∀ u v, ⟪P u, v⟫_ℂ = ⟪u, P v⟫_ℂ) (hc : P (O b) = O (P b)) :
    ‖⟪a, O b⟫_ℂ‖ ≤ ‖a - P a‖ * ‖b‖ + ‖a‖ * ‖P b‖ := by
  have iden : ⟪a, O b⟫_ℂ = ⟪a-P a, O b⟫_ℂ + ⟪a, O (P b)⟫_ℂ := by
    rw [inner_sub_left, hs, hc, sub_add_cancel]
  have contract (v : H) : ‖O v‖ ≤ ‖v‖ :=
    (O.le_opNorm v).trans (by simpa using mul_le_mul_of_nonneg_right hO (norm_nonneg v))
  rw [iden]
  apply (norm_add_le _ _).trans
  exact add_le_add ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (contract b) (norm_nonneg _)))
    ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (contract (P b)) (norm_nonneg _)))

theorem coherence_lost {ι : Type*} {l : Filter ι} {a b : ι → H}
    {O : ι → H →L[ℂ] H} {P : H →L[ℂ] H} {A B : ℝ}
    (hO : ∀ t, ‖O t‖ ≤ 1)
    (hs : ∀ u v, ⟪P u, v⟫_ℂ = ⟪u, P v⟫_ℂ)
    (hc : ∀ t, P (O t (b t)) = O t (P (b t)))
    (ha : ∀ t, ‖a t‖ ≤ A) (hb : ∀ t, ‖b t‖ ≤ B)
    (h1 : Tendsto (fun t => ‖a t - P (a t)‖) l (𝓝 0))
    (h2 : Tendsto (fun t => ‖P (b t)‖) l (𝓝 0)) :
    Tendsto (fun t => ‖⟪a t, O t (b t)⟫_ℂ‖) l (𝓝 0) := by
  have he : Tendsto (fun t => ‖a t-P (a t)‖ * B + A * ‖P (b t)‖) l (𝓝 0) := by
    simpa using (h1.mul_const B).add (h2.const_mul A)
  apply squeeze_zero (fun _ => norm_nonneg _) _ he
  intro t
  exact (cross_bound (hO t) hs (hc t)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hb t) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (ha t) (norm_nonneg _)))

theorem sector_error (a b e : H) (P : H →L[ℂ] H) (hp : ‖P‖ ≤ 1) :
    ‖P (a+b+e) - a‖ ≤ ‖a - P a‖ + ‖P b‖ + ‖e‖ := by
  have h : P (a+b+e) - a = (P a-a) + P b + P e := by simp only [map_add]; abel
  rw [h, norm_sub_rev a]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _)
    ((P.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hp (norm_nonneg e))))

def current (u v : H) := -2 * (⟪u,v⟫_ℂ).im

theorem current_error (u v a b : H) :
    |current u v - current a b| ≤ 2*(‖u-a‖ * ‖v‖ + ‖a‖ * ‖v-b‖) := by
  have h : ⟪u,v⟫_ℂ - ⟪a,b⟫_ℂ = ⟪u-a,v⟫_ℂ + ⟪a,v-b⟫_ℂ := by
    rw [inner_sub_left, inner_sub_right]; ring
  have he : current u v - current a b = -2 * (⟪u,v⟫_ℂ - ⟪a,b⟫_ℂ).im := by
    unfold current; rw [Complex.sub_im]; ring
  rw [he, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (Complex.abs_im_le_norm _).trans
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))

end Records

theorem finite_consensus {ι α : Type*} {l : Filter α} (s : Finset ι)
    {p : α → ℝ} {e : ι → α → ℝ} (hp : ∀ t, 0 ≤ p t)
    (hu : ∀ t, p t ≤ ∑ i ∈ s, e i t)
    (he : ∀ i ∈ s, Tendsto (e i) l (𝓝 0)) : Tendsto p l (𝓝 0) := by
  apply squeeze_zero hp hu
  simpa only [Finset.sum_const_zero] using
    (tendsto_finsetSum (a := fun _ => (0:ℝ)) s he)

theorem energy_floor {e v : ℝ} (hv : v ≤ 2*e) : 0 ≤ 2*e - v := by linarith

theorem no_zero_limit {E c t : ℝ → ℝ} {l : Filter ℝ} [NeBot l] {a : ℝ}
    (ha : 0 < a) (hf : ∀ r, a ≤ E r * t r)
    (hh : ∀ r, E r * t r ≤ c r) (hc : Tendsto c l (𝓝 0)) : False := by
  have hl : a ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hc
    (fun r => (hf r).trans (hh r))
  exact ha.not_ge hl

theorem radial_weight {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (h : b*t ≤ 1) :
    Real.sqrt t / b ≤ 1/(b * Real.sqrt b) := by
  rw [div_le_div_iff₀ hb (by positivity)]
  have hs : Real.sqrt (t*b) ≤ 1 := by
    rw [Real.sqrt_le_iff]; constructor <;> nlinarith
  rw [Real.sqrt_mul ht] at hs
  nlinarith [mul_le_mul_of_nonneg_left hs hb.le]

theorem mellin_speed {z B : ℝ} (hz : 1 ≤ z) (hb : 1 ≤ B) :
    z / Real.sqrt 2 ≤ z^2 / Real.sqrt (1+z^2/B) := by
  have hp : 0 < B := by linarith
  have ht : 0 < z := by linarith
  have hm : 1+z^2/B ≤ (Real.sqrt 2 * z)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (2:ℝ) ≥ 0)]
    have hs : z^2/B ≤ z^2 := by
      rw [div_le_iff₀ hp]
      nlinarith [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hb)]
    nlinarith
  have hu : Real.sqrt (1+z^2/B) ≤ Real.sqrt 2*z :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hm⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hu ht.le]

theorem share_mean {n : ℕ} {a b : ℝ}
    (hfour : a = 3*b)
    (hnorm : (n:ℝ)*a + n*(n-1:ℝ)*b = 1) :
    (n:ℝ)*a = 3/((n:ℝ)+2) := by
  rw [eq_div_iff (by positivity : (n:ℝ)+2 ≠ 0)]
  rw [hfour] at hnorm ⊢
  linarith

theorem angular_fourth (a b : ℝ) (h : 4*a=2*a+6*b) : a=3*b := by linarith

theorem scaled_error {e : ℝ → ℝ} {c : ℝ}
    (he : Tendsto (fun t => Real.sqrt t * e t) atTop (𝓝 c)) :
    Tendsto e atTop (𝓝 0) := by
  have hs : Tendsto (fun t : ℝ => Real.sqrt t) atTop atTop := Real.tendsto_sqrt_atTop
  apply (he.div_atTop hs).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr ht).ne']

theorem quadruple_ratio {e : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (he : Tendsto (fun t => Real.sqrt t * e t) atTop (𝓝 c)) :
    Tendsto (fun t => e (4*t)/e t) atTop (𝓝 (1/2)) := by
  have hh : Tendsto (fun t : ℝ => 4*t) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<4)
  have h := (he.comp hh).div (he.const_mul 2) (mul_ne_zero (by norm_num) hc)
  rw [show c/(2*c)=1/2 by field_simp] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [Function.comp_def, Real.sqrt_mul (by norm_num : (0:ℝ)≤4),
    show Real.sqrt 4 = 2 by norm_num, ← mul_assoc]
  exact mul_div_mul_left _ _ (by positivity : (2:ℝ)*Real.sqrt t ≠ 0)

theorem soft_normalisation (u : ℝ) :
    Real.exp u / (Real.exp u + Real.exp (-u)) +
    Real.exp (-u) / (Real.exp u + Real.exp (-u)) = 1 := by
  rw [← add_div, div_self (by positivity)]

theorem soft_wrong {z : ℝ} :
    Real.exp (-z) / (Real.exp z + Real.exp (-z)) ≤ Real.exp (-z) ^ 2 := by
  rw [div_le_iff₀ (by positivity), sq, mul_assoc]
  apply le_mul_of_one_le_right (by positivity)
  rw [mul_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  exact le_add_of_nonneg_right (by positivity)

theorem shifted_weight {c s a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b)
    (hc : 0 < c) (ht : c^2+s^2=1) (he : b^2 = a^2 - s^2) :
    1 ≤ a / b ∧ a / b ≤ 1 / c := by
  have h : a^2*c^2 ≤ b^2 := by
    have hv : a^2*(c^2+s^2)=a^2 := by rw [ht, mul_one]
    nlinarith [mul_nonneg (show 0 ≤ a^2-1 by nlinarith) (sq_nonneg s)]
  constructor
  · rw [le_div_iff₀ hb]
    nlinarith [sq_nonneg s]
  · rw [div_le_div_iff₀ hb hc]
    nlinarith [show (a*c)^2 ≤ b^2 by rw [mul_pow]; exact h,
      mul_pos (show 0 < a by linarith) hc]

theorem population_cost {ι : Type*} (s : Finset ι) (w x y : ι → ℝ) {L : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, x i ≤ y i)
    (hy : ∀ i ∈ s, y i ≤ L * x i) :
    (∑ i ∈ s, w i * x i) ≤ ∑ i ∈ s, w i * y i ∧
      (∑ i ∈ s, w i * y i) ≤ L * ∑ i ∈ s, w i * x i := by
  constructor
  · exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hx i hi) (hw i hi)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [mul_left_comm L]
    exact mul_le_mul_of_nonneg_left (hy i hi) (hw i hi)

theorem soft_example {η : ℝ} (hl : 0 ≤ η) (hu : η ≤ 0.1) :
    1/Real.cos η ≤ 1.0051 := by
  have h := (Real.one_sub_sq_div_two_le_cos : 1 - η^2/2 ≤ Real.cos η)
  have hp : 0.995 ≤ Real.cos η := by nlinarith
  rw [div_le_iff₀ (by linarith : 0 < Real.cos η)]
  linarith

end
end ClockDilation

#print axioms ClockDilation.cross_bound
#print axioms ClockDilation.coherence_lost
#print axioms ClockDilation.sector_error
#print axioms ClockDilation.current_error
#print axioms ClockDilation.finite_consensus
#print axioms ClockDilation.energy_floor
#print axioms ClockDilation.no_zero_limit
#print axioms ClockDilation.radial_weight
#print axioms ClockDilation.mellin_speed
#print axioms ClockDilation.share_mean
#print axioms ClockDilation.angular_fourth
#print axioms ClockDilation.scaled_error
#print axioms ClockDilation.quadruple_ratio
#print axioms ClockDilation.soft_normalisation
#print axioms ClockDilation.soft_wrong
#print axioms ClockDilation.shifted_weight
#print axioms ClockDilation.population_cost
#print axioms ClockDilation.soft_example
