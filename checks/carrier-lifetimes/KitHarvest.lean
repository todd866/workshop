import Mathlib

/- Finite implications in KIT_HARVEST.md. The probabilistic hypotheses
   (including the mixing estimate) are proved in the accompanying text. -/
namespace KitHarvest
open Finset
noncomputable section

/-- Account for any number of unsuccessful excursions before advancing. -/
theorem advance {d c x : ℝ} (hd : 0 < d) (hc : 0 < c)
    (h : (d+1)*x ≤ d+(1-c)*x) : x ≤ d/(d+c) := by
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- The sum of all prefix survival factors telescopes exactly. -/
theorem tail_sum (f : ℕ → ℝ) (c : ℝ)
    (step : ∀ k : ℕ, (k+1:ℝ)*f (k+1) = (k+1+c)*f k) (D : ℕ) :
    (1+c)*(∑ k ∈ range D, f k) = D*f D := by
  induction D with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    linarith [step d]

/-- Only the attempted escapes from saturated branches incur the error. -/
theorem mean_cap {c a n δ y s : ℝ} (hc : 0 < c)
    (hs : (1+c)*s = n-a) (hy : y ≤ a + s + n*δ) :
    (1+c)*y ≤ n + c*a + (1+c)*n*δ := by
  nlinarith only [hs, mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 1+c)]

theorem monotone_word (k : ℕ) (q : ℝ) (hq : 1 ≤ q) :
    ∑ i ∈ range (k+2), q^(k+i) ≤ ∑ i ∈ range (k+3), q^(k+1+i) := by
  rw [show k+3 = (k+2)+1 from rfl, sum_range_succ _ (k+2)]
  refine le_trans (sum_le_sum (s := range (k+2)) ?_) (le_add_of_nonneg_right ?_)
  · intro i _
    exact pow_le_pow_right₀ hq (by omega)
  · have : 0 ≤ q := by linarith
    positivity

/-- The missing-site mass ratio needed in either stationary computation. -/
theorem omitted (w : ℕ → ℝ) (n : ℕ) (hw : 0 ≤ w n)
    (h : ∀ i < n, (i+1:ℝ)*w (i+1) ≤ w i) :
    ∑ i ∈ range (n+1), (i:ℝ)*w i ≤ ∑ i ∈ range (n+1), w i := by
  rw [sum_range_succ', Nat.cast_zero, zero_mul, add_zero, sum_range_succ w]
  refine le_trans (sum_le_sum ?_) (le_add_of_nonneg_right hw)
  intro i hi
  push_cast
  exact h i (mem_range.mp hi)

/-- Reciprocal gate means control the projected quadratic cost. -/
theorem translation_bound (s : Finset ℕ) (x : ℕ → ℝ) (g : ℕ → ℝ)
    (hg : ∀ i ∈ s, 3/4 ≤ g i) :
    3/4 * (∑ i ∈ s, x i)^2 ≤ s.card * ∑ i ∈ s, g i * (x i)^2 := by
  have h : (∑ i ∈ s, x i)^2 ≤ (s.card:ℝ)*∑ i ∈ s, (x i)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) x
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3/4)).trans ?_
  rw [mul_left_comm, mul_sum]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hg i hi) (sq_nonneg _)) (by positivity)

/-- Count states backward from the fullest level.  A branch truncated
after h steps has mean deficit at most one. -/
theorem deficit (h : ℕ) :
    (∑ i ∈ range (h+1), ((i:ℝ)-1)*(1/2:ℝ)^i) = -((h:ℝ)+1)*(1/2:ℝ)^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, ih, pow_succ _ h]
    push_cast
    ring

/-- Combine the conditional phase variance and the variance of shape means. -/
theorem variance_split {phase projected C e₁ e₂ : ℝ}
    (h₁ : phase ≤ C*e₁) (h₂ : projected ≤ C*e₂) :
    phase + projected ≤ C*(e₁+e₂) := by linarith

theorem comparison_cost {n b : ℝ} (hn : 4096 ≤ n) (hb : b^2 ≤ n) :
    4*n*(2*n+2)*b^2 ≤ 10*n^3 ∧
    4*(n+1)*(n+2)*(2*n+2) ≤ 10*n^3 := by
  have nn : 0 ≤ n := by linarith
  have t := mul_le_mul_of_nonneg_left hn nn
  have u := mul_le_mul_of_nonneg_left t nn
  constructor
  · linarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4*n*(2*n+2))]
  · linarith

theorem plain_lower {m n e y : ℝ} (hn : 4096 ≤ n)
    (hm : n-1 ≤ m) (he : n*e = 3/2*m - 1/2)
    (hy : n*e - 1 ≤ n*y) : 3/2 - 1/1024 ≤ y := by
  apply le_of_mul_le_mul_left _ (by linarith : 0 < n)
  linarith

theorem tagged_upper {n a δ z y : ℝ} (hn : 4096 ≤ n)
    (ha : 300*a ≤ 7*n) (hd : n*δ ≤ 1/4096)
    (hy : n*y ≤ 2*z) (hz : (1+1/2)*z ≤ n + 1/2*a + (1+1/2)*n*δ) :
    y ≤ 4/3 + 1/64 := by
  apply le_of_mul_le_mul_left _ (by linarith : 0 < n)
  linarith

theorem gated_upper {n a δ z y : ℝ} (hn : 4096 ≤ n)
    (ha : 300*a ≤ 14*n) (hd : n*δ ≤ 1/4096)
    (hy : n*y ≤ 2*z) (hz : (1+1/3)*z ≤ n + 1/3*a + (1+1/3)*n*δ) :
    y ≤ 3/2 + 1/40 := by
  apply le_of_mul_le_mul_left _ (by linarith : 0 < n)
  linarith

def advantage (tag plain mixed fee : ℝ) : ℝ :=
  15/16*(tag-plain) + 1/16*mixed - fee

theorem finite_free {tag plain mixed fee : ℝ} (ht : tag ≤ 4/3 + 1/64)
    (hp : 3/2 - 1/1024 ≤ plain) (hm : mixed ≤ 2) (hf : 0 ≤ fee) :
    advantage tag plain mixed fee < -1/64 := by unfold advantage; linarith

theorem finite_gated {tag plain mixed : ℝ} (ht : tag ≤ 3/2 + 1/40)
    (hp : 3/2 - 1/1024 ≤ plain) (hm : mixed ≤ 2) :
    advantage tag plain mixed (1/4) < -1/10 := by unfold advantage; linarith

theorem stationary_win {tag plain mixed fee : ℝ} (ht : 2 - 1/1024 ≤ tag)
    (hp : plain ≤ 3/2) (hm : -2 ≤ mixed) (hf : fee ≤ 1/4) :
    9/100 < advantage tag plain mixed fee := by unfold advantage; linarith

theorem selection_sign {p a b : ℝ} (hp : 0 < p) (hp' : p < 1)
    (ha : 0 < a) (hb : 0 < b) :
    p < p*a/(p*a+(1-p)*b) ↔ b < a := by
  have h : 0 < p*(1-p) := mul_pos hp (by linarith)
  have t : 0 < 1-p := by linarith
  rw [lt_div_iff₀ (by positivity)]
  have e : p*a - p*(p*a+(1-p)*b) = p*(1-p)*(a-b) := by ring
  rw [← sub_pos, e, mul_pos_iff_of_pos_left h, sub_pos]
/-- At a maximal absolute error, a convex average of neighbours cannot
increase it. The holding term is included in that average. -/
theorem residual_bound {err avg h ε : ℝ} (hh : 0 ≤ h)
    (hm : |avg| ≤ |err|) (hr : |(1+h)*err - h*avg| ≤ ε) :
    |err| ≤ ε := by
  have t := abs_add_le ((1+h)*err - h*avg) (h*avg)
  rw [sub_add_cancel, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1+h),
      abs_mul h, abs_of_nonneg hh] at t
  linarith [mul_le_mul_of_nonneg_left hm hh]

def race (gap mixed : ℝ) : ℝ := 99/100*gap + mixed/100 - 7/100

theorem race_reversal {a b c d x y z w : ℝ}
    (ha : a ≤ 30/1000) (hb : 99/1000 ≤ b)
    (hc : c ≤ 45/1000) (hd : 113/1000 ≤ d)
    (hx : x ≤ 2) (hy : -2 ≤ y) (hz : z ≤ 2) (hw : -2 ≤ w) :
    race a x < -1/200 ∧ 1/200 < race b y ∧
    race c z < -1/200 ∧ 1/200 < race d w := by
  unfold race
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith
end
end KitHarvest
