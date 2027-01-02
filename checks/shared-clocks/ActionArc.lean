import Mathlib
namespace ActionArc
open Real Finset

-- Conditional tent transform after integration against a Gamma(3,s) law.
theorem gammaStep (s k : ℝ) (hs : 0 < s) (hk : 0 < k) :
    s^3/k^2 * (1/s-s/(s^2+k^2)) = s^2/(s^2+k^2) := by
  field_simp
  ring

theorem partialFraction (c k s : ℝ) (hc : 0 < c) (hk : 0 < k)
    (hne : c ≠ k) :
    s^2/((s^2+c^2)*(s^2+k^2)) =
      (c^2/(s^2+c^2)-k^2/(s^2+k^2))/(c^2-k^2) := by
  have h : c^2-k^2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hne)
  field_simp
  ring

theorem cauchyStep (c k : ℝ) (hc : 0 < c) (hk : 0 < k) (hne : c ≠ k) :
    (2*c/π)*(c*π/2-k*π/2)/(c^2-k^2) = c/(c+k) := by
  rw [sq_sub_sq]
  have h := sub_ne_zero.mpr hne
  field_simp

theorem smallTent (x : ℝ) (hx : 0 < x) (hh : x ≤ 1/2) :
    1/3 ≤ (sin x/x)^2 := by
  have p := pi_gt_three
  have f := Real.mul_le_sin hx.le (show x ≤ π/2 by linarith)
  have b := (le_div_iff₀ hx).mpr f
  have y : 3/5 ≤ 2/π := by
    rw [le_div_iff₀ pi_pos]
    linarith [pi_lt_d2]
  nlinarith [y.trans b]

theorem tail (k a Q : ℝ) (hk : 0 < k) (ha : 0 < a) (hQ : 0 < Q)
    (v : ℝ) (bound : v ≤ 4/(Q*a^2)) :
    4/k^2*v ≤ 16/(a^2*Q*k^2) := by
  apply le_trans (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 4/k^2))
  exact le_of_eq (by field_simp; norm_num)

theorem quadrature (b u : ℝ) (hu : 0 ≤ u) (hb : u ≤ b) :
    u^2+(sqrt (b^2-u^2))^2=b^2 := by
  rw [sq_sqrt (by nlinarith : 0 ≤ b^2-u^2)]
  ring

theorem envelope (b u k a Q : ℝ) (hu : 0 ≤ u) (hb : u ≤ b)
    (hk : 0 < k) (ha : 0 < a) (hQ : 0 < Q)
    (hs : b ≤ 1/(Q*k^2)) (ht : b-u ≤ 16/(a^2*Q*k^8)) :
    sqrt (b^2-u^2) ≤ 6/(a*Q*k^5) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [sq_sub_sq, mul_comm (b+u)]
  apply le_trans (mul_le_mul ht (show b+u ≤ 2/(Q*k^2) by
    rw [show (2:ℝ)/(Q*k^2)=2*(1/(Q*k^2)) by ring]
    linarith) (by linarith) (by positivity))
  field_simp
  norm_num

theorem density {ι : Type} (s : Finset ι) (b θ : ι → ℝ)
    (p : ℝ) (hb : ∀ i, 0 ≤ b i) (cap : p+2*(∑ i ∈ s, b i) ≤ 1) :
    0 ≤ 1-p+2*(∑ i ∈ s, b i*sin (θ i)) := by
  have h : (∑ i ∈ s, -(b i)) ≤ ∑ i ∈ s, b i*sin (θ i) := by
    apply sum_le_sum
    intro i _
    nlinarith [mul_le_mul_of_nonneg_left (neg_one_le_sin (θ i)) (hb i)]
  rw [sum_neg_distrib] at h
  linarith

theorem price (a Q p h : ℝ) (hq : 64 ≤ a*Q)
    (hp : p ≤ 3/(a*Q)) (hh : h ≤ 30/(a*Q)) :
    p+2*h < 1 := by
  have t : 0 < a*Q := by linarith
  rw [le_div_iff₀ t] at hp hh
  apply lt_of_mul_lt_mul_right _ t.le
  linarith

theorem cross (u v c : ℝ) :
    (u+0)^2 + (0+v)^2 - (u^2 + v^2 + 2*c*(u*0+0*v)) = 0 := by ring

theorem markLoss (p : ℝ) (hp : 0 < p) (hq : p < 1) :
    0 < 1-(p^2+(1-p)^2) := by
  nlinarith [mul_pos hp (sub_pos.mpr hq)]

theorem width (a : ℝ) (ha : 0 < a) (ht : a ≤ 1) :
    2*π < 2*π+3*a ∧ 2*π+3*a < 4*π := by
  constructor <;> linarith [pi_gt_three]

end ActionArc
