import Mathlib
namespace ActionHarmonic
open Real

-- Orthogonal complex coefficients, in real coordinates.
theorem orthogonal (x y u v : ℝ) (h : x*u+y*v=0) :
    (x^2-y^2-(u^2-v^2))^2+(2*x*y-2*u*v)^2=(x^2+y^2+u^2+v^2)^2 := by
  linear_combination -4*(x*u+y*v)*h

theorem disk (x y a b : ℝ) :
    ((x-a)^2-(y-b)^2)^2+(2*(x-a)*(y-b))^2=((x-a)^2+(y-b)^2)^2 := by ring

theorem necessary (x y d e r : ℝ)
    (triangle : x+y ≤ d+r+e) (ha : d ≤ 1-x) (hb : e ≤ 1-y) :
    2*(x+y)-2 ≤ r := by linarith

theorem impossible (r : ℝ) (hr : r^2=4/(1+2*(171/100:ℝ)))
    (h : 2*(4/(1+(171/100:ℝ)))-2 ≤ r) : False := by
  norm_num at hr h
  nlinarith

theorem sineBand (s : ℝ) (hs : -1 ≤ s) (ht : s ≤ 1) :
    0 ≤ 1/2+2*((7/25)*s+(3/100)*(3*s-4*s^3)) := by
  have k : 0 ≤ 12*s*(1-s)+25 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ s+1 by linarith)]
  nlinarith [mul_nonneg (show 0 ≤ s+1 by linarith) k]

theorem triple (t : ℝ) :
    cos (3*t)=4*cos t^3-3*cos t ∧ sin (3*t)=3*sin t-4*sin t^3 := by
  rw [cos_three_mul, sin_three_mul]
  constructor <;> ring

theorem decrease (c r : ℝ) (hc : -1 ≤ c) (ht : c ≤ 1)
    (hr : 0 ≤ r) (hs : r < 1) :
    0 < 1-2*c*r+r^2 ∧ 1-2*c*r+r^2 ≤ 4 := by
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right ht hr, sq_pos_of_pos (sub_pos.mpr hs)]
  · nlinarith [mul_le_mul_of_nonneg_right hc hr]

theorem seriesBound (z : ℝ) (hz : 0 < z) (hh : z ≤ 4) (n : ℕ) :
    (∑ j ∈ Finset.range n, (1-z/4)^j)/4 ≤ 1/z := by
  have g := geom_sum_mul (1-z/4) n
  have p : 0 ≤ (1-z/4)^n := pow_nonneg (by linarith) n
  rw [le_div_iff₀ hz]
  linarith

theorem truncate (c x : ℝ) (hx : -1 ≤ x) (ht : x ≤ 1) (hc : -1 ≤ c)
    (he : c ≤ x) (w : ℝ) (hw : x ≤ c+w) :
    4*x^3-3*x ≤ 4*c^3-3*c+9*w := by
  have b : x^2+x*c+c^2 ≤ 3 := by nlinarith [sq_nonneg (x-c)]
  nlinarith [mul_le_mul_of_nonneg_right b (sub_nonneg.mpr he)]

theorem blur (q Q k : ℝ) (hq : 0 < q) (h : q ≤ Q) (hk : 0 ≤ k) :
    1/(1+q*k)*(sqrt ((1+q*k)/(1+Q*k)))^2=1/(1+Q*k) := by
  have hQ := lt_of_lt_of_le hq h
  rw [sq_sqrt (by positivity)]
  field_simp


theorem common (x y u v t : ℝ) (orth : x*u+y*v=0) :
    (t*x+t*u)^2+(t*y+t*v)^2=t^2*(x^2+y^2+u^2+v^2) := by
  linear_combination 2*t^2*orth

theorem logRatio (q Q k : ℝ) (hq : 0 < q) (h : q ≤ Q) (hk : 0 ≤ k) :
    exp ((log (1+q*k)-log (1+Q*k))/2)=sqrt ((1+q*k)/(1+Q*k)) := by
  have hQ := lt_of_lt_of_le hq h
  rw [← log_div (by positivity) (by positivity)]
  symm
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [sq, ← exp_add, add_halves, exp_log (by positivity)]

end ActionHarmonic
