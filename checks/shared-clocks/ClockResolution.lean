import Mathlib

/-! CLOCK_RESOLUTION.md. Bounds for recovering the least directional
derivative of the focusing variable and testing the collinear boundary. -/
namespace ClockResolution
noncomputable section

/-- No frequency-dependent amplification of a velocity perturbation.
    a and b bound |w'| and k |w|. -/
theorem mode_control {a b h u : ℝ} (hu : 0 ≤ u)
    (he : a^2+b^2 ≤ u^2) (hh : h ≤ a+3*b/2) : h ≤ 5*u/2 := by
  have ha : a ≤ u := by nlinarith [sq_nonneg b]
  have hb : b ≤ u := by nlinarith [sq_nonneg a]
  linarith

/-- The minimum over a whole cone of directions is stable even when
    the minimising direction changes. -/
theorem min_gap {X : Type*} (f g : X → ℝ) (i j : X) {ε : ℝ}
    (hf : ∀ z, f i ≤ f z) (hg : ∀ z, g j ≤ g z)
    (h : ∀ z, |f z-g z| ≤ ε) : |f i-g j| ≤ ε := by
  rw [abs_le]
  constructor
  · linarith [(abs_le.mp (h i)).1, hg i]
  · linarith [(abs_le.mp (h j)).2, hf j]

theorem orbit_tail {z p q r : ℝ} (hz : 0 < z)
    (hpos : z*p ≤ q) (htail : q ≤ r) : p ≤ r/z := by
  rw [le_div_iff₀ hz, mul_comm]
  exact hpos.trans htail

/-- The same finite answer bounds both the late and the instantaneous floor. -/
theorem clock_interval {x y d : ℝ} (hx : 0 ≤ x)
    (he : |x-y| ≤ d) :
    (max 0 (y-d))^2 ≤ x^2 ∧ x^2 ≤ (y+d)^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp he
  constructor
  · exact pow_le_pow_left₀ (le_max_left _ _) (max_le hx (by linarith)) 2
  · exact pow_le_pow_left₀ hx (by linarith) 2

theorem pair_overlap (c : ℝ) : (1+c^2)/2 = 1-(1-c^2)/2 := by ring

theorem paired_bound {c A β : ℝ} (hc : c^2 ≤ 1)
    {m : ℕ} (hm : β*A^2/2 ≤ m) :
    ((1+c^2)/2)^m ≤ Real.exp (-(β*A^2*(1-c^2))/4) := by
  have he : (1+c^2)/2 ≤ Real.exp (-(1-c^2)/2) := by
    linarith [Real.add_one_le_exp (-(1-c^2)/2)]
  refine (pow_le_pow_left₀ (by positivity) he m).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hc)]

theorem poisson_lower_tail {p rate : ℝ} (hl : 0 ≤ rate)
    (h : p * Real.exp (-rate/2) ≤ Real.exp (rate*(Real.exp (-1)-1))) :
    p ≤ Real.exp (-rate/8) := by
  have hi : Real.exp (-1) ≤ 3/8 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.exp_one_gt_d9]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-rate/2))
  rw [← Real.exp_add]
  exact h.trans (Real.exp_le_exp.mpr (by nlinarith))

theorem angle_overlap {δ c : ℝ} (hδ : 0 ≤ δ) (hs : δ ≤ 1/2)
    (hc : 0 ≤ c) (he : c^2 = 1-δ) : Real.exp (-δ) ≤ c := by
  have h1 := Real.add_one_le_exp (2*δ)
  have h2 : (Real.exp (-δ))^2 ≤ 1-δ := by
    rw [sq, ← Real.exp_add, show -δ + -δ = -(2*δ) by ring, Real.exp_neg,
        inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1-δ by linarith)]
  nlinarith [Real.exp_pos (-δ)]

theorem binary_error {r x : ℝ} (hx : x^2 ≤ 1-r^2) :
    r^2/4 ≤ (1-x)/2 := by nlinarith [sq_nonneg (1-x)]

theorem lower_test {r x A b δ : ℝ} (h : Real.exp (-(A^2*b*δ)) ≤ r)
    (hx : x^2 ≤ 1-r^2) : Real.exp (-(2*A^2*b*δ))/4 ≤ (1-x)/2 := by
  have hh := pow_le_pow_left₀ (Real.exp_pos _).le h 2
  rw [sq (Real.exp _), ← Real.exp_add] at hh
  rw [show -(2*A^2*b*δ) = -(A^2*b*δ) + -(A^2*b*δ) by ring]
  linarith [binary_error hx]

/-- Fourier weights with a positive density have their maximum at zero. -/
theorem sector_max {a b : ℝ} (hab : a ≤ b) (w : ℝ → ℝ)
    (hw : Continuous w) (h : ∀ x, 0 ≤ w x) (j : ℝ) :
    (∫ x in a..b, Real.cos (j*x)*w x) ≤ ∫ x in a..b, w x := by
  refine intervalIntegral.integral_mono_on hab (Continuous.intervalIntegrable
    (show Continuous (fun x => Real.cos (j*x)*w x) by fun_prop) _ _) (hw.intervalIntegrable _ _) ?_
  intro x _
  simpa using mul_le_mul_of_nonneg_right (Real.cos_le_one (j*x)) (h x)

/-- Split low occupations off before applying the pair test. -/
theorem split_miss {p low good z p₁ p₂ e : ℝ} (hz : 0 < z) (hp : p = low+good)
    (hl : low*z ≤ p₁+p₂) (hg : good ≤ e) :
    p ≤ e+(p₁+p₂)/z := by
  have h := (le_div_iff₀ hz).mpr hl
  linarith

/-- If the separation shrinks with the amplitude, only the product
    of squared amplitude and squared sine controls the first term. -/
theorem consistent {miss gap bad : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (h : ∀ i, 0 ≤ miss i ∧ miss i ≤ Real.exp (-b*gap i/4)+bad i)
    (hg : Filter.Tendsto gap Filter.atTop Filter.atTop)
    (ht : Filter.Tendsto bad Filter.atTop (nhds 0)) :
    Filter.Tendsto miss Filter.atTop (nhds 0) := by
  have hu : Filter.Tendsto (fun i => b/4*gap i) Filter.atTop Filter.atTop :=
    hg.const_mul_atTop (by positivity)
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp hu
  have hd := he.add ht
  rw [zero_add] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd (fun i => (h i).1) ?_
  intro i
  change miss i ≤ Real.exp (-(b/4*gap i))+bad i
  rw [show -(b/4*gap i) = -b*gap i/4 by ring]
  exact (h i).2

/-- Transfer the concentration of exchanged counts to the exact
    probability of a null result in a fixed pair of number sectors. -/
theorem exchange_squeeze {δ : ℝ} (_hδ : 0 ≤ δ) (h : δ < 1) (n : ℕ) :
    Real.exp (-(n*δ)/(1-δ)) ≤ (1-δ)^n ∧ (1-δ)^n ≤ Real.exp (-(n*δ)) := by
  have hp := sub_pos.mpr h
  have lo : Real.exp (-δ/(1-δ)) ≤ 1-δ := by
    rw [neg_div, Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hp.le)
    field_simp
    linarith
  have hi : 1-δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  have hl := pow_le_pow_left₀ (Real.exp_pos _).le lo n
  have hu := pow_le_pow_left₀ hp.le hi n
  rw [← Real.exp_nat_mul] at hl hu
  rw [show -(↑n * δ)/(1-δ) = ↑n * (-δ/(1-δ)) by ring,
      show -(↑n * δ) = ↑n*(-δ) by ring]
  exact ⟨hl,hu⟩

theorem critical_window (d : ℕ → ℝ) (n : ℕ → ℕ) {x : ℝ}
    (hp : ∀ i, 0 ≤ d i ∧ d i < 1)
    (h : Filter.Tendsto d Filter.atTop (nhds 0))
    (ha : Filter.Tendsto (fun i => (n i:ℝ)*d i) Filter.atTop (nhds x)) :
    Filter.Tendsto (fun i => (1-d i)^(n i)) Filter.atTop (nhds (Real.exp (-x))) := by
  have hl := (ha.neg.div ((tendsto_const_nhds (x := (1:ℝ))).sub h)
    (by norm_num)).rexp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hl) ha.neg.rexp
    (fun i => (exchange_squeeze (hp i).1 (hp i).2 (n i)).1)
    (fun i => (exchange_squeeze (hp i).1 (hp i).2 (n i)).2)

end
end ClockResolution

#print axioms ClockResolution.mode_control
#print axioms ClockResolution.min_gap
#print axioms ClockResolution.orbit_tail
#print axioms ClockResolution.clock_interval
#print axioms ClockResolution.pair_overlap
#print axioms ClockResolution.paired_bound
#print axioms ClockResolution.poisson_lower_tail
#print axioms ClockResolution.angle_overlap
#print axioms ClockResolution.binary_error
#print axioms ClockResolution.lower_test
#print axioms ClockResolution.sector_max
#print axioms ClockResolution.split_miss
#print axioms ClockResolution.consistent
#print axioms ClockResolution.exchange_squeeze
#print axioms ClockResolution.critical_window
