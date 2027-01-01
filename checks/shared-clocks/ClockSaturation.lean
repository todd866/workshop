import Mathlib

/-! Scalar components of the nonlinear dust relay. The field algebra,
Gaussian coupling, domain estimates and state construction are analytic. -/
namespace ClockSaturation
noncomputable section
open Real Finset

def bracket (i j : ℕ) : ℝ := if i < j then 1 else if j < i then -1 else 0
def step (i j : ℕ) : ℝ := if j ≤ i then 1 else 0
def spike (i j : ℕ) : ℝ := if i = j then 1 else 0

/-- The auxiliaries are dual to the field increments, including Z₀. -/
theorem dual (i j : ℕ) :
    step i j - (if i = 0 then 0 else step (i-1) j) = spike i j := by
  unfold step spike
  split_ifs <;> first | omega | norm_num

/-- Subtracting the preceding auxiliary from each increment kills the bracket. -/
theorem canonical (i j : ℕ) :
    bracket i j - (if i = 0 then 0 else bracket (i-1) j)
      - (if j = 0 then 0 else bracket i (j-1))
      + (if i = 0 ∨ j = 0 then 0 else bracket (i-1) (j-1))
      - (if j = 0 then 0 else spike i (j-1))
      + (if i = 0 then 0 else spike j (i-1)) = 0 := by
  unfold bracket spike
  split_ifs <;> first | omega | norm_num

/-- The innovation Nⱼ commutes with Y₀. -/
theorem initial_bracket (j : ℕ) :
    bracket 0 (j+1) - bracket 0 j - spike 0 j = 0 := by
  unfold bracket spike
  split_ifs <;> first | omega | norm_num

/-- Successive differences of the X's plus pointer terms. -/
theorem innovations_bracket (i j : ℕ) :
    bracket (i+1) (j+1) - bracket (i+1) j - bracket i (j+1) + bracket i j
      - spike (i+1) j + spike i (j+1) = 0 := by
  unfold bracket spike
  split_ifs <;> first | omega | norm_num

theorem cancel_shift (f : ℝ → ℝ) (d x x' q q' p : ℝ) :
    x' + q' + (d - p + f (x+q+d)) =
      (x+q+d) + f (x+q+d) + (x'-x+q'-q-p) := by ring

theorem difference_bound (a b : ℝ) :
    (a-b)^2 ≤ 4 * ((a^2+b^2)/2) := by nlinarith [sq_nonneg (a+b)]

theorem midpoint (a b u : ℝ) (hu : |u| ≤ 1) :
    ((a+b)/2+u-a)^2 ≤ (a-b)^2/2+2 := by
  have h : u^2 ≤ 1 := by nlinarith [abs_le.mp hu]
  nlinarith [sq_nonneg ((b-a)/2-u)]

/-- A second-moment bound rules out too much unmatched mass at large distance. -/
theorem small_gap_mass (δ e good bad : ℝ) (hd : 0 < δ) (he : 0 < e)
    (hs : δ ≤ good+bad) (hm : (8*e/δ)*bad ≤ 4*e) : δ/2 ≤ good := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hd] at hm
  have h : bad ≤ δ/2 := by
    by_contra! hb
    nlinarith
  linarith

theorem meeting (δ e good m : ℝ) (hg : δ/2 ≤ good)
    (hm : good * (2/√π * exp (-2 - 4*e/δ)) ≤ m) :
    (exp (-2)/√π)*δ * exp (-(4*e/δ)) ≤ m := by
  refine le_trans ?_ hm
  rw [sub_eq_add_neg, Real.exp_add]
  have ht : 0 ≤ 2/√π * exp (-2) * exp (-(4*e/δ)) := by positivity
  convert mul_le_mul_of_nonneg_right hg ht using 1 <;> ring

/-- Tangency of exp at zero avoids a separate Jensen lemma. -/
theorem loss_step (c δ n e m : ℝ) (hc : 0 < c) (hd : 0 < δ) (hn : 0 < n)
    (hm : c*δ * exp (-(4*e/δ)) ≤ m) :
    1 + log (c*δ*n) - 4*e/δ ≤ n*m := by
  have h := Real.add_one_le_exp (log (c*δ*n) + -(4*e/δ))
  rw [Real.exp_add, Real.exp_log (by positivity)] at h
  linarith [mul_le_mul_of_nonneg_left hm hn.le]

/-- The costs refer to the outputs after each of n fresh kicks. -/
theorem cumulative (n : ℕ) (hn : 0 < n) (c δ : ℝ) (hc : 0 < c) (hd : 0 < δ)
    (e m : ℕ → ℝ) (hm : ∀ i ∈ range n, c*δ * exp (-(4*e i/δ)) ≤ m i)
    (hdis : ∑ i ∈ range n, m i ≤ 1) :
    δ * n / 4 * log (c*δ*n) ≤ ∑ i ∈ range n, e i := by
  have h := sum_le_sum (s := range n) (fun i hi =>
    loss_step c δ n (e i) (m i) hc hd (by positivity) (hm i hi))
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
      ← sum_div, ← mul_sum, ← mul_sum] at h
  have hh := mul_le_mul_of_nonneg_left hdis (Nat.cast_nonneg (α := ℝ) n)
  have h' : (n:ℝ) * log (c*δ*n) ≤ (4*∑ i ∈ range n, e i)/δ := by linarith
  rw [le_div_iff₀ hd] at h'
  linarith

/-- On the good event a saturated sign alternates with margin. -/
theorem phase (a y z : ℕ → ℝ) (s : ℝ) (hs : |s| = 1)
    (clip : ℝ → ℝ) (hc : ∀ t, 1 ≤ t → clip t = 1)
    (ho : ∀ t, clip (-t) = -clip t) (ha : ∀ i, 0 < a i)
    (seed : a 0 / 2 ≤ s * y 0)
    (err : ∀ i, |z i| ≤ a (i+1)/2)
    (h : ∀ i, y (i+1) = -(a (i+1)) * clip (2*y i/a i) + z i) (n : ℕ) :
    a n / 2 ≤ ((-1:ℝ)^n * s) * y n := by
  induction n with
  | zero => simpa
  | succ i ih =>
    let b := (-1:ℝ)^i * s
    have hb : |b| = 1 := by simp [b,abs_mul,abs_pow,hs]
    change a i / 2 ≤ b * y i at ih
    have hr : 1 ≤ b * (2*y i/a i) := by
      rw [← mul_div_assoc, le_div_iff₀ (ha i)]
      linarith
    have ht : b * clip (2*y i/a i) = 1 := by
      have hx := hc _ hr
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hb with h1|h1
      · simpa [h1] using hx
      · simpa [h1,ho] using hx
    have he : b*z i ≤ a (i+1)/2 := calc
      _ ≤ |b*z i| := le_abs_self _
      _ ≤ _ := by simpa [abs_mul,hb] using err i
    rw [h i, pow_succ, show (-1:ℝ)^i * -1 * s = -b by unfold b; ring]
    nlinarith [congrArg (fun x : ℝ => a (i+1)*x) ht]

theorem budget_sum (n : ℕ) :
    (∑ i ∈ range n, (1:ℝ)/((i+1)*(i+2))) = 1 - 1/(n+1:ℝ) := by
  induction n with
  | zero => norm_num
  | succ i ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    field_simp
    ring

theorem tail_cost (v K t : ℝ) (hv : 0 < v) (hk : 0 < K) (ht : 0 < t) :
    2 * exp (-(8*v*log (K*t))/(8*v)) = (2/K)*(1/t) := by
  rw [show -(8*v*log (K*t))/(8*v) = -log (K*t) by field_simp,
      exp_neg,exp_log (by positivity)]
  field_simp

theorem rms_cost (a s z : ℝ) (hs : |s| ≤ 1) :
    (-a*s+z)^2 ≤ 2*a^2+2*z^2 := by
  have h : s^2 ≤ 1 := by nlinarith [abs_le.mp hs]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg a),sq_nonneg (a*s+z)]

theorem growth_ratio (K t : ℝ) (hk : 3 ≤ K) (ht : 1 ≤ t) :
    log (K*(t+1)*(t+2)) ≤ 2 * log (K*t*(t+1)) := by
  have h₁ : 0 < K := by linarith
  have h₂ : 0 < t := by linarith
  rw [← show log ((K*t*(t+1))^2) = 2 * log (K*t*(t+1)) by rw [Real.log_pow]; norm_num]
  apply Real.log_le_log (by positivity)
  have h : t+2 ≤ K*t := by nlinarith
  have hm : K*t ≤ K*t*(t+1) := by nlinarith [mul_nonneg h₁.le (sq_nonneg t)]
  calc
    _ ≤ K*(t+1)*(K*t) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (K*t*(t+1))*K := by ring
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

/-- On a wrong-sign interval of unit length the Gaussian density admits
a uniform lower bound. The variance is 1/2. -/
theorem wrong_sign_bound (u m : ℝ) (h : |u| ≤ 1) :
    exp (-2-2*m^2) ≤ exp (-((u-m)^2)) := by
  apply Real.exp_le_exp.mpr
  have hu : u^2 ≤ 1 := by nlinarith [abs_le.mp h]
  nlinarith [sq_nonneg (u+m)]

theorem surviving_mass (ρ e good bad : ℝ) (hr : 0 < ρ) (he : 0 < e)
    (hs : ρ ≤ good+bad) (hm : (2*e/ρ)*bad ≤ e) : ρ/2 ≤ good := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hr] at hm
  have h : bad ≤ ρ/2 := by
    by_contra! hb
    nlinarith
  linarith

theorem failure (ρ e good m : ℝ) (hg : ρ/2 ≤ good)
    (hm : good * (exp (-2-4*e/ρ)/√π) ≤ m) :
    (exp (-2)/(2*√π))*ρ*exp (-(4*e/ρ)) ≤ m := by
  refine le_trans ?_ hm
  have ht : 0 ≤ exp (-2-4*e/ρ)/√π := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hg ht)
  rw [sub_eq_add_neg (-2:ℝ), Real.exp_add]
  exact le_of_eq (by ring)

/-- A linear budget forces any prescribed positive survival probability to
fail beyond an explicit finite horizon. Applies to both choices of c. -/
theorem finite_horizon (n : ℕ) (hn : 0 < n) (c ρ b : ℝ) (hc : 0 < c) (hr : 0 < ρ)
    (e m : ℕ → ℝ) (hm : ∀ i ∈ range n, c*ρ * exp (-(4*e i/ρ)) ≤ m i)
    (hdis : ∑ i ∈ range n, m i ≤ 1) (cap : ∑ i ∈ range n, e i ≤ n*b) :
    c*ρ*n ≤ exp (4*b/ρ) := by
  have h := le_trans (cumulative n hn c ρ hc hr e m hm hdis) cap
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [← Real.log_le_iff_le_exp (by positivity), le_div_iff₀ hr]
  apply le_of_mul_le_mul_left _ hn'
  linarith

end
end ClockSaturation

#print axioms ClockSaturation.dual
#print axioms ClockSaturation.canonical
#print axioms ClockSaturation.initial_bracket
#print axioms ClockSaturation.innovations_bracket
#print axioms ClockSaturation.cancel_shift
#print axioms ClockSaturation.difference_bound
#print axioms ClockSaturation.midpoint
#print axioms ClockSaturation.small_gap_mass
#print axioms ClockSaturation.meeting
#print axioms ClockSaturation.loss_step
#print axioms ClockSaturation.cumulative
#print axioms ClockSaturation.phase
#print axioms ClockSaturation.budget_sum
#print axioms ClockSaturation.tail_cost
#print axioms ClockSaturation.rms_cost
#print axioms ClockSaturation.growth_ratio
#print axioms ClockSaturation.wrong_sign_bound
#print axioms ClockSaturation.surviving_mass
#print axioms ClockSaturation.failure
#print axioms ClockSaturation.finite_horizon
