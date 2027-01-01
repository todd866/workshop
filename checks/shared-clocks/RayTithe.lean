import Mathlib

/-! Algebra for the asynchronous load and local funding estimates.
See CLOCK_RAY_TITHE.md for the stochastic process and spectral reduction. -/
namespace RayTithe
noncomputable section
open Real Finset

theorem tap (r u x y : ℝ) (h : r^2 + u^2 = 1) :
    (r*x + u*y)^2 + (u*x - r*y)^2 = x^2+y^2 ∧
    r*(r*x+u*y)+u*(u*x-r*y) = x ∧
    u*(r*x+u*y)-r*(u*x-r*y) = y := by
  refine ⟨?_,?_,?_⟩
  · linear_combination (x^2+y^2)*h
  · linear_combination x*h
  · linear_combination y*h

theorem ledger (a d b : ℝ) :
    (a+d)^2+(a-d)^2 =
      2*((1-b)*a)^2 + 2*d^2 + 2*(b*(2-b))*a^2 := by ring

theorem spectral (b h l W S J K L : ℝ)
    (hw : W = b*(2-b)*h) (he : S = W+l) (hk : b*K+L=1)
    (hc : 2*h = S*J + b^2*h*K + l*L) :
    W*(2-b+(b+b*(2-b))*L) = S*b*(2-b)*(J+L) := by
  rw [hw] at he ⊢
  linear_combination b*(2-b)*hc + b^2*(2-b)*h*hk - b*(2-b)*L*he

def denom (b L : ℝ) := 2-b+(b+b*(2-b))*L

theorem response_gap (b t a c j k u v : ℝ)
    (hj : (1-b)*j=a/t-1) (hk : (1-b)*k=c/t-1)
    (hu : (1-b)*u=1-2*b*j) (hv : (1-b)*v=1-2*b*k) (hb : b < 1) :
    (j+u)*denom b v - (k+v)*denom b u = 2*(a/t-c/t) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hb.ne')
  unfold denom
  linear_combination 2*(1-b)*(hj-hk) + (2-b-(b+b*(2-b))*k)*hu -
    (2-b-(b+b*(2-b))*j)*hv

theorem ratio_step (q t r : ℝ) (ht : 0 ≤ t) (hr : 0 ≤ r) (hq : r ≤ q*t) :
    (r+t)/(1+t*r) ≤ (q+1)*t := by
  apply le_trans (b := r+t)
  · exact div_le_self (by linarith) (by nlinarith)
  · linarith

theorem cold (n b j l w : ℝ) (hn : 4 ≤ n) (hb : 0 < b)
    (hs : 4096*n^2*b ≤ 1) (hj : (1-b)*j ≤ n-1)
    (hl : l ∈ Set.Icc (0:ℝ) 1) (hw : 0 ≤ w)
    (eq : w * denom b l = b*(2-b)*(j+l)) :
    n*w ≤ 1/2048 := by
  have h : b ≤ 1/2 := by
    nlinarith [mul_le_mul_of_nonneg_right (show (16:ℝ) ≤ n^2 by nlinarith) hb.le]
  have hd : 2-b ≤ denom b l := by
    unfold denom
    nlinarith [mul_nonneg (show 0 ≤ b+b*(2-b) by nlinarith) hl.1]
  have he : w ≤ b*(j+l) := by
    apply le_of_mul_le_mul_right _ (show 0 < 2-b by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hd hw]
  have hj' : j+l ≤ 2*n := by
    by_cases h0 : 0 ≤ j
    · nlinarith [hl.2]
    · linarith [hl.2]
  have hh : w ≤ b*(2*n) := he.trans (mul_le_mul_of_nonneg_left hj' hb.le)
  nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ n by linarith)]

theorem mean_gain (b n : ℝ) (hb : 0 < b) (hh : b ≤ 1/2) (hn : 4 ≤ n) :
    3/4*(1-(1-2*b/n)^2) ≤ 2*(b*(2-b))/n := by
  have hp : 0 < n := by linarith
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ n*b by positivity) (show 0 ≤ 1-2*b by linarith)]

theorem first_visits (r left : ℕ → ℝ) (m : ℕ)
    (h : ∀ i, left i = r i + left (i+1)) :
    2*(∑ i ∈ range m, r i * left (i+1)) =
      (left 0)^2-(left m)^2-∑ i ∈ range m, (r i)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, h m] at *
    nlinarith

theorem coverage (n z q : ℝ) (hn : 4 ≤ n) (he : 2*z=n^2-q) (hq : q ≤ 2*n) :
    n^2/4 ≤ z := by nlinarith

theorem adaptive (n v w z : ℝ) (hn : 0 < n) (hv : 0 ≤ v)
    (hz : n^2/4 ≤ z) (hw : 1/2*(3/4)*(v/n)*(1/(12*n))*z ≤ w) :
    v/128 ≤ w := by
  apply le_trans _ hw
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hz hv]

theorem limited (x r v n : ℝ) (hn : 0 < n) (h : v/128 ≤ n*x+r)
    (hr : r ≤ v/256) : 4*(v/(1024*n)) ≤ x := by
  field_simp
  linarith

theorem protect (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 2) :
    exp (-x/4) ≤ 1-3*x/16 := by
  have h := convexOn_exp.2 (Set.mem_univ (-1/2 : ℝ)) (Set.mem_univ (0:ℝ))
    (show 0 ≤ x/2 by linarith [hx.1]) (show 0 ≤ 1-x/2 by linarith [hx.2]) (by ring)
  have h0 : exp (-1/2) ≤ 5/8 := by
    rw [show (-1:ℝ)/2=-(1/2) by ring, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 1/2 by norm_num)]
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h
  rw [show x/2*(-1/2) = -x/4 by ring] at h
  nlinarith [hx.1]

theorem rival (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 2) :
    exp (x/4) ≤ 1+x/3 := by
  have h := convexOn_exp.2 (Set.mem_univ (1/2 : ℝ)) (Set.mem_univ (0:ℝ))
    (show 0 ≤ x/2 by linarith [hx.1]) (show 0 ≤ 1-x/2 by linarith [hx.2]) (by ring)
  have h0 : exp (1/2) ≤ 5/3 := by
    have hsq : exp (1/2)^2 = exp 1 := by rw [sq, ← exp_add]; norm_num
    nlinarith [exp_one_lt_d9]
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h
  rw [show x/2*(1/2) = x/4 by ring] at h
  nlinarith [hx.1]

theorem credit_mgf (h x z : ℝ) (hx : 4*h ≤ x)
    (hz : z ≤ 1-3*x/16) :
    exp (h/4)*z ≤ exp (-h/2) := by
  rw [show -h/2 = h/4 + -(3*h/4) by ring, exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  linarith [Real.add_one_le_exp (-(3*h/4))]

theorem rival_mgf (h x z : ℝ) (hx : x ≤ h/2)
    (hz : z ≤ 1+x/3) : z ≤ exp (h/6) := by
  linarith [Real.add_one_le_exp (h/6)]

theorem common_series (a z : ℝ) (ha : 3/4*(1-z^2) ≤ a) (m : ℕ) :
    3/4*(1-(z^2)^m) ≤ ∑ i ∈ Finset.range m, a*(z^2)^i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith [mul_le_mul_of_nonneg_right ha (show 0 ≤ (z^2)^m by positivity)]

theorem upper_lag (a : ℝ) (hu : a ≤ 1) (m : ℕ) :
    (1-a)^m ≤ exp (-(m*a)) := by
  rw [← mul_neg, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg a) _

theorem race_bound (n p r a b : ℝ) (hn : 0 < n)
    (hr : r ≤ 1/(300*n)) (ha : a ≤ 1/(300*n)) (hb : b ≤ 1/(300*n))
    (hp : p ≤ n*(r+a+b)) : p ≤ 1/100 := by
  apply le_trans hp
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hr ha) hb) hn.le)
  field_simp
  norm_num

end
end RayTithe
