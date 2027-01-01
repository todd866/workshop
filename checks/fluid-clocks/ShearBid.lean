import Mathlib

/-! Algebra for two-stroke selection in SHEAR_BID.md.
Transport, probability and differentiation of the averaged work are on paper. -/
namespace ShearBid
noncomputable section
open Real

theorem blind (x b : ℝ) (hx : 0 ≤ cos x) :
    (cos (x-b)+cos (-x-b))/2 ≤ cos x := by
  rw [cos_sub, cos_sub, cos_neg, sin_neg]
  nlinarith [mul_nonneg hx (sub_nonneg.mpr (cos_le_one b))]

theorem first_response (x : ℝ) :
    HasDerivAt (fun g : ℝ => cos (x-g*sin x)-cos x) (sin x ^ 2) 0 := by
  convert (((hasDerivAt_id' (0:ℝ)).mul_const (sin x)).const_sub x).cos.sub_const (cos x) using 1
  simp
  ring

theorem slope_control (x g : ℝ) :
    |sin x * sin (x-g*sin x)-sin x^2| ≤ |g| *sin x^2 := by
  have h := Real.abs_sin_sub_sin_le (x-g*sin x) x
  rw [show x-g*sin x-x = -(g*sin x) by ring, abs_neg, abs_mul] at h
  rw [show sin x * sin (x-g*sin x)-sin x^2 =
    sin x*(sin (x-g*sin x)-sin x) by ring, abs_mul]
  calc
    _ ≤ |sin x| *(|g| *|sin x|) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by rw [show |sin x| *(|g| *|sin x|) = |g| *|sin x|^2 by ring, sq_abs]

theorem slope_ceiling (x g : ℝ) (hx : 0 ≤ x) (hs : x ≤ 11/7*sin x)
    (hg : g ≤ 6/5) :
    sin x * sin (x-g*sin x) ≤ (11/7-g)*sin x^2 := by
  have p : 0 ≤ sin x := by linarith
  have q : 0 ≤ 11/7-g := by linarith
  apply le_trans (b := sin x*((11/7-g)*sin x))
  · apply mul_le_mul_of_nonneg_left _ p
    by_cases h : 0 ≤ x-g*sin x
    · linarith [Real.sin_le h]
    · have lo : 0 ≤ -(x-g*sin x) := by linarith
      have hi : -(x-g*sin x) ≤ π := by
        nlinarith [Real.sin_le_one x, Real.pi_gt_three, mul_nonneg (sub_nonneg.mpr hg) p]
      have z := Real.sin_nonneg_of_nonneg_of_le_pi lo hi
      rw [Real.sin_neg] at z
      linarith [mul_nonneg p q]
  · exact le_of_eq (by ring)

theorem solo_profit (g c w : ℝ) (hl : 1/5 ≤ g) (hu : g ≤ 6/5)
    (hc : c ≤ 3/10) (hw : g-g^2/2 ≤ w) :
    6/125 ≤ w-c*g^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),
    mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg g)]

theorem costlier (x y c : ℝ) (hx : 0 ≤ x) (hxy : x < y)
    (hc : 1/4 ≤ c) : c*x^2 < c*y^2 := by
  exact mul_lt_mul_of_pos_left (by nlinarith) (by linarith)

theorem uphill (x y c p w : ℝ) (hy : y ≤ 2/5)
    (hxy : x < y) (grid : y-x ≤ 1/5)
    (cl : 1/4 ≤ c) (cu : c ≤ 3/10) (pl : 10/11 ≤ p) (pu : p ≤ 1)
    (hw : (1-max (-x) y)/2 ≤ w) :
    3/100 ≤ p*w-c*(x+y) := by
  have pp : 0 ≤ p := by linarith
  rcases le_total (-x) y with h|h
  · rw [max_eq_right h] at hw
    have a : 3/10 ≤ w := by linarith
    have b : 0 ≤ x+y := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr pl) (sub_nonneg.mpr a),
      mul_nonneg (sub_nonneg.mpr cu) b]
  · rw [max_eq_left h] at hw
    have b : 0 ≤ -(x+y) := by linarith
    have d := mul_nonneg (sub_nonneg.mpr cl) b
    have m := mul_le_mul_of_nonneg_left hw pp
    by_cases q : 0 ≤ 1+x
    · nlinarith [mul_nonneg (sub_nonneg.mpr pl) q]
    · nlinarith [mul_nonneg (sub_nonneg.mpr pu) (show 0 ≤ -(1+x) by linarith)]

theorem left_wall (a d : ℝ) (ha : a ≤ 33/25) (hd : 7/50 ≤ d) :
    1/50 ≤ d-a/2*((2/5)^2-(1/5)^2) := by linarith

theorem right_wall (a d : ℝ) (ha : 1 ≤ a)
    (hd : d ≤ 11/7*(6/5-2/5)-((6/5)^2-(2/5)^2)/2) :
    1/50 ≤ a/2*((6/5)^2-(2/5)^2)-d := by linarith

theorem barrier (M a : ℝ) (hM : 12 ≤ M) (ha : 1/50 ≤ a) :
    M/125 ≤ (M-2)/2*a := by
  nlinarith [mul_nonneg (show 0 ≤ M-2 by linarith) (sub_nonneg.mpr ha)]

theorem response (x w g : ℝ) (hx : 0 ≤ x)
    (lo : 3/5*x ≤ w) (hi : w ≤ x) (gl : 1/5 ≤ g) (gu : g ≤ 6/5) :
    |x-g*w| ≤ 22/25*x := by
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr gu) (show 0 ≤ w by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr gl) (show 0 ≤ w by linarith)]

theorem actual_gain (d z p a w : ℝ) (hd : 0 < d)
    (limit : 3/100 ≤ p*w-a)
    (error : |z-d*(p*w-a)| ≤ d/100) : d/50 ≤ z := by
  linarith [(abs_le.mp error).1, mul_le_mul_of_nonneg_left limit hd.le]

theorem scaled_cost (m g L u : ℝ) (hL : 0 < L) (hu : 0 < u) :
    (g/u*m)^2 = g^2*(-L*m/u)^2/L^2 := by
  field_simp

theorem cost_ratio (c M : ℝ) (cl : 1/4 ≤ c) (cu : c ≤ 3/10)
    (hM : 12 ≤ M) : 1 ≤ 4*c*(M-1)/(M-2) ∧ 4*c*(M-1)/(M-2) ≤ 33/25 := by
  have p : 0 < M-2 := by linarith
  rw [le_div_iff₀ p, div_le_iff₀ p]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr cl) (show 0 ≤ M-1 by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr cu) (show 0 ≤ M-1 by linarith)]

theorem scaled_wall (M v a : ℝ) (hM : 12 ≤ M) (ha : 1/50 ≤ a)
    (err : |v-(M-2)/2*a| ≤ 3*M/1000) : M/200 ≤ v := by
  linarith [barrier M a hM ha, (abs_le.mp err).1]

theorem mixed_invasion (M i X Y Z C d : ℝ) (hM : 12 ≤ M) (hi : 1 ≤ i)
    (hj : i ≤ M-1) (left : d ≤ (M-2)/(M-1)*(Z-X)-C)
    (right : d ≤ (M-2)/(M-1)*(Y-Z)-C) :
    d ≤ ((i-1)*Y+(M-2*i)*Z-(M-i-1)*X)/(M-1)-C := by
  have p : 0 < M-1 := by linarith
  rw [div_mul_eq_mul_div, le_sub_iff_add_le, le_div_iff₀ p] at left right
  rw [le_sub_iff_add_le, le_div_iff₀ p]
  apply le_of_mul_le_mul_left _ (show 0 < M-2 by linarith)
  nlinarith only [mul_le_mul_of_nonneg_left left (show 0 ≤ M-1-i by linarith),
    mul_le_mul_of_nonneg_left right (sub_nonneg.mpr hi)]

theorem reverse_flow (a b c w v u : ℝ) (hw : 0 < w) (hv : 0 ≤ v)
    (hb : b ≤ u) (ha : a ≤ 1) (balance : w*c=v*a*b) (b0 : 0 ≤ b) :
    c ≤ v/w*u := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hw]
  have h := mul_le_mul_of_nonneg_left (show a*b ≤ u by nlinarith) hv
  nlinarith only [h, balance]

theorem drift_bound (M t : ℝ) (hM : 0 < M) (ht : 0 < t) :
    (1-exp (-t))/(1-exp (-(M*t))) ≤ (1+M*t)/M := by
  have p : 0 < 1-exp (-(M*t)) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    exact neg_neg_of_pos (mul_pos hM ht)
  rw [div_le_div_iff₀ p hM]
  have h : (1+M*t)*exp (-(M*t)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
    linarith [Real.add_one_le_exp (M*t)]
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) hM.le]

theorem left_slope (x a v : ℝ) (hx : x ≤ 2/5) (al : 1 ≤ a) (au : a ≤ 33/25)
    (h : 1-|x| ≤ v) : 9/125 ≤ v-a*x := by
  by_cases p : 0 ≤ x
  · rw [abs_of_nonneg p] at h
    nlinarith [mul_nonneg (sub_nonneg.mpr au) p]
  · rw [abs_of_nonpos (le_of_not_ge p)] at h
    nlinarith [mul_nonneg (sub_nonneg.mpr al) (neg_nonneg.mpr (le_of_not_ge p))]

theorem right_slope (x a v : ℝ) (hx : 6/5 ≤ x) (ha : 1 ≤ a)
    (h : v ≤ 11/7-6/5+(x-6/5)) : v-a*x ≤ -4/5 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ x by linarith)]

theorem excess_charge (k benefit charge : ℝ)
    (positive : 0 < k) (high : k*benefit < charge) :
    benefit - charge/k < 0 := by
  rw [sub_neg, lt_div_iff₀ positive]
  linarith

end
end ShearBid
